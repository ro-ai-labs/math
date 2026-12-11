/* High-speed C ECDLP solvers for synthetic secp256k1-like prime-field curves
 * (y^2 = x^3 + a*x + b mod p, p < 2^62).
 *
 * Implements:
 *   1. bsgs_neg_c: Baby-step Giant-step with y-negation symmetry (sqrt(2n) work)
 *      and Montgomery 64-way batch inversion for baby and giant steps.
 *   2. pollard_rho_glv6_c: Distinguished-point Pollard rho using 6-fold GLV+negation
 *      automorphism equivalence classes (for a == 0, p % 3 == 1; 2-fold fallback otherwise),
 *      64-way Montgomery batch inversion, cycle perturbation, and optional multi-threading.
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

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % p);
}

static uint64_t powmod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) res = mulmod(res, base, mod);
        base = mulmod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static uint64_t invmod(uint64_t a, uint64_t p) {
    if (a == 0) return 0;
    int64_t t = 0, newt = 1;
    uint64_t r = p, newr = a;
    while (newr != 0) {
        uint64_t q = r / newr;
        int64_t tmp_t = t - (int64_t)q * newt;
        t = newt; newt = tmp_t;
        uint64_t tmp_r = r - q * newr;
        r = newr; newr = tmp_r;
    }
    if (r > 1) return 0;
    return (t < 0) ? (uint64_t)(t + (int64_t)p) : (uint64_t)t;
}

typedef struct {
    int inf;
    uint64_t x, y;
} aff_pt;

static aff_pt aff_add(aff_pt P, aff_pt Q, uint64_t a, uint64_t p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    uint64_t lam;
    if (P.x == Q.x) {
        if (addmod(P.y, Q.y, p) == 0) return (aff_pt){1, 0, 0};
        uint64_t num = addmod(mulmod(3, mulmod(P.x, P.x, p), p), a, p);
        uint64_t den = addmod(P.y, P.y, p);
        lam = mulmod(num, invmod(den, p), p);
    } else {
        uint64_t num = submod(Q.y, P.y, p);
        uint64_t den = submod(Q.x, P.x, p);
        lam = mulmod(num, invmod(den, p), p);
    }
    uint64_t x3 = submod(submod(mulmod(lam, lam, p), P.x, p), Q.x, p);
    uint64_t y3 = submod(mulmod(lam, submod(P.x, x3, p), p), P.y, p);
    return (aff_pt){0, x3, y3};
}

static aff_pt aff_neg(aff_pt P, uint64_t p) {
    if (P.inf) return P;
    return (aff_pt){0, P.x, (P.y == 0) ? 0 : (p - P.y)};
}

static aff_pt aff_mul(uint64_t k, aff_pt P, uint64_t a, uint64_t p) {
    aff_pt res = {1, 0, 0};
    aff_pt cur = P;
    while (k > 0) {
        if (k & 1ULL) res = aff_add(res, cur, a, p);
        k >>= 1;
        if (k > 0) cur = aff_add(cur, cur, a, p);
    }
    return res;
}

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t hash_u64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

/* Batch-64 add: dst[i] = dst[i] + addend (for W <= 64 active slots). */
#define BATCH_W 64
static void batch_add_const(aff_pt *pts, int count, aff_pt addend, uint64_t a, uint64_t p) {
    uint64_t dx[BATCH_W], pref[BATCH_W], inv_dx[BATCH_W];
    int bad[BATCH_W];
    for (int i = 0; i < count; ++i) {
        if (pts[i].inf || addend.inf || pts[i].x == addend.x) {
            bad[i] = 1;
            dx[i] = 1;
        } else {
            bad[i] = 0;
            dx[i] = submod(addend.x, pts[i].x, p);
        }
    }
    pref[0] = dx[0];
    for (int i = 1; i < count; ++i) {
        pref[i] = mulmod(pref[i - 1], dx[i], p);
    }
    uint64_t inv_all = invmod(pref[count - 1], p);
    for (int i = count - 1; i > 0; --i) {
        inv_dx[i] = mulmod(inv_all, pref[i - 1], p);
        inv_all = mulmod(inv_all, dx[i], p);
    }
    inv_dx[0] = inv_all;
    for (int i = 0; i < count; ++i) {
        if (bad[i]) {
            pts[i] = aff_add(pts[i], addend, a, p);
        } else {
            uint64_t lam = mulmod(submod(addend.y, pts[i].y, p), inv_dx[i], p);
            uint64_t x3 = submod(submod(mulmod(lam, lam, p), pts[i].x, p), addend.x, p);
            uint64_t y3 = submod(mulmod(lam, submod(pts[i].x, x3, p), p), pts[i].y, p);
            pts[i] = (aff_pt){0, x3, y3};
        }
    }
}

/* =========================================================================
 * 1. Negation-Symmetry Batch-64 Montgomery BSGS (n <= ~2^44 practical RAM)
 * ========================================================================= */
typedef struct {
    uint64_t key_x;
    uint32_t j_val;
    uint8_t used;
} bsgs_entry;

uint64_t bsgs_neg_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy,
    uint64_t rx, uint64_t ry,
    uint64_t *out_ops
) {
    (void)b;
    aff_pt G = {0, gx % p, gy % p};
    aff_pt R = {0, rx % p, ry % p};
    if (G.x == R.x) {
        *out_ops = 1;
        if (G.y == R.y) return 1;
        return n - 1;
    }

    uint64_t M = (uint64_t)ceil(sqrt((double)n / 2.0)) + 2ULL;
    /* Power-of-2 hash table size >= 2*(M+1) */
    size_t cap = 64;
    while (cap < (size_t)(2 * M + 16)) cap <<= 1;
    bsgs_entry *tab = (bsgs_entry *)calloc(cap, sizeof(bsgs_entry));
    if (!tab) {
        *out_ops = 0;
        return 0;
    }
    size_t mask = cap - 1;
    uint64_t ops = 0;

    /* Compute baby steps j = 0 .. M in batches of 64 using stride 64*G */
    aff_pt cur_pts[BATCH_W];
    cur_pts[0] = (aff_pt){1, 0, 0};
    for (int w = 1; w < BATCH_W; ++w) {
        cur_pts[w] = aff_add(cur_pts[w - 1], G, a, p);
        ops++;
    }
    aff_pt stride_G = aff_add(cur_pts[BATCH_W - 1], G, a, p);
    ops++;

    for (uint64_t base = 0; base <= M; base += BATCH_W) {
        int cnt = (base + BATCH_W <= M + 1) ? BATCH_W : (int)(M + 1 - base);
        for (int w = 0; w < cnt; ++w) {
            if (!cur_pts[w].inf) {
                size_t idx = (size_t)hash_u64(cur_pts[w].x) & mask;
                while (tab[idx].used && tab[idx].key_x != cur_pts[w].x) {
                    idx = (idx + 1) & mask;
                }
                if (!tab[idx].used) {
                    tab[idx].used = 1;
                    tab[idx].key_x = cur_pts[w].x;
                    tab[idx].j_val = (uint32_t)(base + (uint64_t)w);
                }
            }
        }
        if (base + BATCH_W <= M) {
            batch_add_const(cur_pts, BATCH_W, stride_G, a, p);
            ops += BATCH_W;
        }
    }

    /* Giant steps: Q_i = R - i * (2*M*G) for i = 0 .. ceil(n / (2*M)) + 1 */
    uint64_t twoM = 2ULL * M;
    aff_pt step2M = aff_mul(twoM, G, a, p);
    aff_pt neg_step2M = aff_neg(step2M, p);
    ops += 64;

    aff_pt g_pts[BATCH_W];
    g_pts[0] = R;
    for (int w = 1; w < BATCH_W; ++w) {
        g_pts[w] = aff_add(g_pts[w - 1], neg_step2M, a, p);
        ops++;
    }
    aff_pt stride_giant = aff_mul(BATCH_W, neg_step2M, a, p); /* = -BATCH_W * step2M */
    ops += 2;

    uint64_t max_i = (n / twoM) + 3ULL;
    uint64_t found_k = 0;
    for (uint64_t base_i = 0; base_i <= max_i && found_k == 0; base_i += BATCH_W) {
        for (int w = 0; w < BATCH_W; ++w) {
            uint64_t i_val = base_i + (uint64_t)w;
            if (g_pts[w].inf) {
                uint64_t k_cand = ((__uint128_t)i_val * twoM) % n;
                if (k_cand > 0) {
                    aff_pt chk = aff_mul(k_cand, G, a, p);
                    if (!chk.inf && chk.x == R.x && chk.y == R.y) { found_k = k_cand; break; }
                }
            } else {
                size_t idx = (size_t)hash_u64(g_pts[w].x) & mask;
                while (tab[idx].used) {
                    if (tab[idx].key_x == g_pts[w].x) {
                        uint64_t j = tab[idx].j_val;
                        uint64_t im = (uint64_t)(((__uint128_t)i_val * twoM) % n);
                        uint64_t cands[2] = { addmod(im, j, n), submod(im, j % n, n) };
                        for (int c = 0; c < 2; ++c) {
                            if (cands[c] > 0) {
                                aff_pt chk = aff_mul(cands[c], G, a, p);
                                if (!chk.inf && chk.x == R.x && chk.y == R.y) {
                                    found_k = cands[c];
                                    break;
                                }
                            }
                        }
                        if (found_k != 0) break;
                    }
                    idx = (idx + 1) & mask;
                }
                if (found_k != 0) break;
            }
        }
        if (found_k == 0) {
            batch_add_const(g_pts, BATCH_W, stride_giant, a, p);
            ops += BATCH_W;
        }
    }

    free(tab);
    *out_ops = ops;
    return found_k;
}

/* =========================================================================
 * 2. GLV 6-Orbit Batch-64 Montgomery Distinguished-Point Pollard Rho
 * ========================================================================= */
#define RHO_PARTITIONS 1024

typedef struct {
    uint64_t x, y;
    uint64_t a, b;
    uint8_t used;
} dp_entry;

typedef struct {
    dp_entry *tab;
    size_t mask;
    size_t count;
    pthread_mutex_t lock;
    volatile uint64_t found_k;
    volatile uint64_t total_ops;
} shared_dp_state;

typedef struct {
    uint64_t p, a, b, n;
    aff_pt G, R;
    int glv_enabled;
    uint64_t omega, omega2;
    uint64_t lam, lam2;
    uint64_t dp_mask;
    uint64_t max_stale;
    aff_pt step_pts[RHO_PARTITIONS];
    uint64_t step_ca[RHO_PARTITIONS];
    uint64_t step_cb[RHO_PARTITIONS];
    uint64_t seed;
    uint64_t max_ops;
    shared_dp_state *shared;
} rho_worker_ctx;

static inline void canon_point(
    const rho_worker_ctx *ctx, aff_pt *pt, uint64_t *ca, uint64_t *cb
) {
    if (pt->inf) return;
    uint64_t p = ctx->p, n = ctx->n;
    uint64_t mult = 1;
    if (ctx->glv_enabled) {
        uint64_t x0 = pt->x;
        uint64_t x1 = mulmod(x0, ctx->omega, p);
        uint64_t x2 = mulmod(x0, ctx->omega2, p);
        uint64_t xmin = x0;
        if (x1 < xmin) { xmin = x1; mult = ctx->lam; }
        if (x2 < xmin) { xmin = x2; mult = ctx->lam2; }
        pt->x = xmin;
    }
    if (pt->y > p - pt->y) {
        pt->y = p - pt->y;
        mult = (mult == 0) ? 0 : (n - mult);
    }
    if (mult != 1) {
        *ca = mulmod(*ca, mult, n);
        *cb = mulmod(*cb, mult, n);
    }
}

static void init_walk(const rho_worker_ctx *ctx, uint64_t *rng, aff_pt *pt, uint64_t *ca, uint64_t *cb, uint64_t *stale) {
    *ca = (splitmix64(rng) % (ctx->n - 1)) + 1;
    *cb = (splitmix64(rng) % (ctx->n - 1)) + 1;
    *pt = aff_add(aff_mul(*ca, ctx->G, ctx->a, ctx->p), aff_mul(*cb, ctx->R, ctx->a, ctx->p), ctx->a, ctx->p);
    canon_point(ctx, pt, ca, cb);
    *stale = 0;
}

static void *rho_worker_thread(void *arg) {
    rho_worker_ctx *ctx = (rho_worker_ctx *)arg;
    shared_dp_state *sh = ctx->shared;
    uint64_t p = ctx->p, a_c = ctx->a, n = ctx->n;

    aff_pt pts[BATCH_W];
    uint64_t ca[BATCH_W], cb[BATCH_W], stale[BATCH_W];
    uint64_t prev1_x[BATCH_W], prev2_x[BATCH_W];
    int part[BATCH_W];
    uint64_t dx[BATCH_W], pref[BATCH_W], inv_dx[BATCH_W];
    int bad[BATCH_W];

    uint64_t rng = ctx->seed;
    for (int w = 0; w < BATCH_W; ++w) {
        init_walk(ctx, &rng, &pts[w], &ca[w], &cb[w], &stale[w]);
        prev1_x[w] = UINT64_MAX;
        prev2_x[w] = UINT64_MAX;
    }

    uint64_t local_ops = 0;
    while (sh->found_k == 0 && (ctx->max_ops == 0 || local_ops < ctx->max_ops)) {
        for (int w = 0; w < BATCH_W; ++w) {
            if (pts[w].inf || stale[w] > ctx->max_stale || pts[w].x == prev2_x[w]) {
                init_walk(ctx, &rng, &pts[w], &ca[w], &cb[w], &stale[w]);
                prev1_x[w] = UINT64_MAX;
                prev2_x[w] = UINT64_MAX;
            }
            if ((pts[w].x & ctx->dp_mask) == 0) {
                pthread_mutex_lock(&sh->lock);
                if (sh->found_k == 0) {
                    size_t idx = (size_t)hash_u64(pts[w].x) & sh->mask;
                    int collided = 0;
                    while (sh->tab[idx].used) {
                        if (sh->tab[idx].x == pts[w].x && sh->tab[idx].y == pts[w].y) {
                            collided = 1;
                            uint64_t db = submod(cb[w], sh->tab[idx].b, n);
                            if (db != 0) {
                                uint64_t da = submod(sh->tab[idx].a, ca[w], n);
                                uint64_t k_cand = mulmod(da, invmod(db, n), n);
                                if (k_cand > 0) {
                                    aff_pt chk = aff_mul(k_cand, ctx->G, a_c, p);
                                    if (!chk.inf && chk.x == ctx->R.x && chk.y == ctx->R.y) {
                                        sh->found_k = k_cand;
                                    }
                                }
                            } else {
                                /* Identical relation / self-loop: perturb walk cleanly */
                                pts[w] = aff_add(pts[w], ctx->G, a_c, p);
                                ca[w] = addmod(ca[w], 1, n);
                                canon_point(ctx, &pts[w], &ca[w], &cb[w]);
                                stale[w] = 0;
                            }
                            break;
                        }
                        idx = (idx + 1) & sh->mask;
                    }
                    if (!collided && sh->found_k == 0 && sh->count * 2 < sh->mask) {
                        sh->tab[idx].used = 1;
                        sh->tab[idx].x = pts[w].x;
                        sh->tab[idx].y = pts[w].y;
                        sh->tab[idx].a = ca[w];
                        sh->tab[idx].b = cb[w];
                        sh->count++;
                    }
                }
                pthread_mutex_unlock(&sh->lock);
                if (sh->found_k != 0) break;
            }
            part[w] = (int)((pts[w].x * 0x9e3779b97f4a7c15ULL >> 54) & (RHO_PARTITIONS - 1));
            aff_pt st = ctx->step_pts[part[w]];
            if (pts[w].inf || pts[w].x == st.x) {
                bad[w] = 1;
                dx[w] = 1;
            } else {
                bad[w] = 0;
                dx[w] = submod(st.x, pts[w].x, p);
            }
        }
        if (sh->found_k != 0) break;

        /* Montgomery simultaneous inversion across all 64 walks */
        pref[0] = dx[0];
        for (int w = 1; w < BATCH_W; ++w) {
            pref[w] = mulmod(pref[w - 1], dx[w], p);
        }
        uint64_t inv_all = invmod(pref[BATCH_W - 1], p);
        for (int w = BATCH_W - 1; w > 0; --w) {
            inv_dx[w] = mulmod(inv_all, pref[w - 1], p);
            inv_all = mulmod(inv_all, dx[w], p);
        }
        inv_dx[0] = inv_all;

        for (int w = 0; w < BATCH_W; ++w) {
            prev2_x[w] = prev1_x[w];
            prev1_x[w] = pts[w].x;
            int idx = part[w];
            aff_pt st = ctx->step_pts[idx];
            if (bad[w]) {
                pts[w] = aff_add(pts[w], st, a_c, p);
            } else {
                uint64_t lam = mulmod(submod(st.y, pts[w].y, p), inv_dx[w], p);
                uint64_t nx = submod(submod(mulmod(lam, lam, p), pts[w].x, p), st.x, p);
                uint64_t ny = submod(mulmod(lam, submod(pts[w].x, nx, p), p), pts[w].y, p);
                pts[w] = (aff_pt){0, nx, ny};
            }
            ca[w] = addmod(ca[w], ctx->step_ca[idx], n);
            cb[w] = addmod(cb[w], ctx->step_cb[idx], n);
            canon_point(ctx, &pts[w], &ca[w], &cb[w]);
            stale[w]++;
        }
        local_ops += BATCH_W;
    }

    __sync_fetch_and_add(&sh->total_ops, local_ops);
    return NULL;
}

uint64_t pollard_rho_glv6_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy,
    uint64_t rx, uint64_t ry,
    uint64_t seed,
    int num_threads,
    uint64_t max_ops,
    uint64_t *out_ops
) {
    (void)b;
    aff_pt G = {0, gx % p, gy % p};
    aff_pt R = {0, rx % p, ry % p};
    if (G.x == R.x) {
        *out_ops = 1;
        return (G.y == R.y) ? 1 : (n - 1);
    }

    int glv_enabled = 0;
    uint64_t omega = 1, omega2 = 1, lam = 1, lam2 = 1;
    if (a == 0 && (p % 3 == 1) && n > 3 && ((n - 1) % 3 == 0)) {
        uint64_t g = 2;
        while (1) {
            omega = powmod(g, (p - 1) / 3, p);
            if (omega != 1) break;
            g++;
        }
        omega2 = mulmod(omega, omega, p);
        aff_pt phi_G = {0, mulmod(omega, G.x, p), G.y};
        uint64_t gn = 2;
        while (1) {
            lam = powmod(gn, (n - 1) / 3, n);
            if (lam != 1) break;
            gn++;
        }
        aff_pt test_pt = aff_mul(lam, G, a, p);
        if (test_pt.inf || test_pt.x != phi_G.x || test_pt.y != phi_G.y) {
            lam = submod(n - 1, lam, n);
        }
        lam2 = mulmod(lam, lam, n);
        glv_enabled = 1;
    }

    /* Choose DP frequency matching curve size */
    int n_bits = 64 - __builtin_clzll(n);
    int dp_bits = (n_bits <= 16) ? 0 : (n_bits / 4 - 2);
    if (dp_bits < 0) dp_bits = 0;
    if (dp_bits > 13) dp_bits = 13;
    uint64_t dp_mask = (dp_bits == 0) ? 0ULL : ((1ULL << dp_bits) - 1ULL);
    uint64_t max_stale = (dp_bits == 0) ? 128ULL : (6ULL << dp_bits);

    /* Allocate shared DP hash table */
    double sym = glv_enabled ? 6.0 : 2.0;
    double exp_steps = sqrt(3.141592653589793 * (double)n / (2.0 * sym));
    size_t exp_dps = (size_t)(exp_steps / (double)(1ULL << dp_bits)) + 256;
    size_t cap = 1024;
    while (cap < exp_dps * 8) cap <<= 1;
    if (cap > (1ULL << 23)) cap = (1ULL << 23); /* Cap DP table to ~256 MB */

    shared_dp_state sh;
    sh.tab = (dp_entry *)calloc(cap, sizeof(dp_entry));
    sh.mask = cap - 1;
    sh.count = 0;
    pthread_mutex_init(&sh.lock, NULL);
    sh.found_k = 0;
    sh.total_ops = 0;

    /* Initialize 1024 step points via 32 + 32 base points batched (64 invmods total, ~0.05ms) */
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;
    aff_pt A_pts[32], B_pts[32];
    uint64_t A_ca[32], A_cb[32], B_ca[32], B_cb[32];
    for (int i = 0; i < 32; ++i) {
        A_ca[i] = (splitmix64(&rng) % (n - 1)) + 1;
        A_cb[i] = (splitmix64(&rng) % (n - 1)) + 1;
        A_pts[i] = aff_add(aff_mul(A_ca[i], G, a, p), aff_mul(A_cb[i], R, a, p), a, p);
        B_ca[i] = (splitmix64(&rng) % (n - 1)) + 1;
        B_cb[i] = (splitmix64(&rng) % (n - 1)) + 1;
        B_pts[i] = aff_add(aff_mul(B_ca[i], G, a, p), aff_mul(B_cb[i], R, a, p), a, p);
    }
    aff_pt step_pts[RHO_PARTITIONS];
    uint64_t step_ca[RHO_PARTITIONS], step_cb[RHO_PARTITIONS];
    for (int i = 0; i < 32; ++i) {
        aff_pt tmp_pts[32];
        for (int j = 0; j < 32; ++j) {
            int idx = i * 32 + j;
            step_ca[idx] = addmod(A_ca[i], B_ca[j], n);
            step_cb[idx] = addmod(A_cb[i], B_cb[j], n);
        }
        memcpy(tmp_pts, B_pts, sizeof(B_pts));
        batch_add_const(tmp_pts, 32, A_pts[i], a, p);
        for (int j = 0; j < 32; ++j) {
            step_pts[i * 32 + j] = tmp_pts[j];
        }
    }

    if (num_threads < 1) num_threads = 1;
    if (num_threads > 8) num_threads = 8;

    pthread_t threads[8];
    rho_worker_ctx ctxs[8];
    for (int t = 0; t < num_threads; ++t) {
        ctxs[t].p = p; ctxs[t].a = a; ctxs[t].b = b; ctxs[t].n = n;
        ctxs[t].G = G; ctxs[t].R = R;
        ctxs[t].glv_enabled = glv_enabled;
        ctxs[t].omega = omega; ctxs[t].omega2 = omega2;
        ctxs[t].lam = lam; ctxs[t].lam2 = lam2;
        ctxs[t].dp_mask = dp_mask;
        ctxs[t].max_stale = max_stale;
        memcpy(ctxs[t].step_pts, step_pts, sizeof(step_pts));
        memcpy(ctxs[t].step_ca, step_ca, sizeof(step_ca));
        memcpy(ctxs[t].step_cb, step_cb, sizeof(step_cb));
        ctxs[t].seed = seed + (uint64_t)(t + 1) * 0x517cc1b727220a95ULL;
        ctxs[t].max_ops = (max_ops == 0) ? 0 : (max_ops / (uint64_t)num_threads + BATCH_W);
        ctxs[t].shared = &sh;
    }

    if (num_threads == 1) {
        rho_worker_thread(&ctxs[0]);
    } else {
        for (int t = 0; t < num_threads; ++t) {
            pthread_create(&threads[t], NULL, rho_worker_thread, &ctxs[t]);
        }
        for (int t = 0; t < num_threads; ++t) {
            pthread_join(threads[t], NULL);
        }
    }

    pthread_mutex_destroy(&sh.lock);
    free(sh.tab);
    *out_ops = sh.total_ops;
    return sh.found_k;
}
