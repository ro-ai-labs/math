/* Ultra-fast Montgomery-domain ECDLP solvers for secp256k1-like prime fields (p < 2^62).
 * Implements:
 *   1. pollard_rho_glv6_v2_c: Pure Montgomery-domain arithmetic (zero hardware divisions
 *      in the step loop via REDC), binary GCD inverse, 128-way batch inversion,
 *      branchless 6-orbit GLV+negation canonicalization, and 256-shard lock-free-style DPs.
 *   2. pollard_rho_glv6_multi_c: Multi-target K-key shared distinguished-point landmark solver
 *      with Union-Find affine relation graph achieving O(sqrt(n / (6*K))) work per key.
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

/* Montgomery multiplication: computes a * b * R^{-1} mod p, R = 2^64, p odd < 2^63 */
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

/* Binary GCD inverse mod odd p (0 < a < p < 2^63) - zero division instructions */
static uint64_t invmod_odd(uint64_t a, uint64_t p) {
    if (a == 0) return 0;
    uint64_t u = a, v = p;
    uint64_t x1 = 1, x2 = 0;
    while (u != 1 && v != 1) {
        while ((u & 1ULL) == 0) {
            u >>= 1;
            x1 = (x1 & 1ULL) ? ((x1 + p) >> 1) : (x1 >> 1);
        }
        while ((v & 1ULL) == 0) {
            v >>= 1;
            x2 = (x2 & 1ULL) ? ((x2 + p) >> 1) : (x2 >> 1);
        }
        if (u >= v) {
            u -= v;
            x1 = (x1 >= x2) ? (x1 - x2) : (x1 + p - x2);
        } else {
            v -= u;
            x2 = (x2 >= x1) ? (x2 - x1) : (x2 + p - x1);
        }
    }
    return (u == 1) ? x1 : x2;
}

static uint64_t powmod_slow(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) res = mulmod_slow(res, base, mod);
        base = mulmod_slow(base, base, mod);
        exp >>= 1;
    }
    return res;
}

typedef struct {
    int inf;
    uint64_t x, y;
} aff_pt;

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
    aff_pt res = {1, 0, 0};
    aff_pt cur = P;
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

#define V2_BATCH 128
#define V2_PARTS 1024
#define DP_SHARDS 256

typedef struct {
    uint64_t x, y;
    uint64_t a, b;
    int32_t key_id;
    uint8_t used;
} dp_slot_v2;

typedef struct {
    dp_slot_v2 *tab;
    size_t mask;
    size_t count;
    pthread_mutex_t locks[DP_SHARDS];
    volatile int stop_flag;
    volatile uint64_t found_k;
    volatile uint64_t total_ops;
} dp_shared_v2;

/* Multi-target Union-Find shared state */
typedef struct {
    int K;
    const aff_pt *targets;
    uint64_t *out_ks;
    int *solved;
    int *parent;
    uint64_t *uf_u;
    uint64_t *uf_v;
    int solved_cnt;
    pthread_mutex_t uf_lock;
} multi_uf_state;

typedef struct {
    uint64_t p, pinv, R2, R3;
    uint64_t a, b, n, ninv, nR2;
    aff_pt G, R;
    aff_pt G_mont;
    int glv_enabled;
    uint64_t omega_m, omega2_m;
    uint64_t lam_std, lam2_std;
    uint64_t m1_n, m_neg1_n, m_lam_n, m_neg_lam_n, m_lam2_n, m_neg_lam2_n;
    uint64_t dp_mask;
    uint64_t max_stale;
    uint64_t step_mx[V2_PARTS], step_my[V2_PARTS];
    uint64_t step_ca[V2_PARTS];
    uint64_t seed;
    uint64_t max_ops;
    dp_shared_v2 *shared;
    multi_uf_state *multi; /* NULL for single-key solver */
} worker_v2_ctx;

/* Branchless Montgomery 6-orbit canonicalization in BOTH F_p (mx,my) and Z/nZ (ca,cb). ZERO divisions. */
static inline void canon_mont_v2(
    const worker_v2_ctx *ctx, uint64_t *mx, uint64_t *my, uint64_t *ca, uint64_t *cb
) {
    uint64_t p = ctx->p, pinv = ctx->pinv, n = ctx->n, ninv = ctx->ninv;
    uint64_t pos_m = ctx->m1_n;
    uint64_t neg_m = ctx->m_neg1_n;
    if (ctx->glv_enabled) {
        uint64_t x0 = *mx;
        uint64_t x1 = mont_mul(x0, ctx->omega_m, p, pinv);
        uint64_t x2 = mont_mul(x0, ctx->omega2_m, p, pinv);
        uint64_t xmin = x0;
        int c1 = (x1 < xmin);
        xmin = c1 ? x1 : xmin;
        pos_m = c1 ? ctx->m_lam_n : pos_m;
        neg_m = c1 ? ctx->m_neg_lam_n : neg_m;
        int c2 = (x2 < xmin);
        *mx = c2 ? x2 : xmin;
        pos_m = c2 ? ctx->m_lam2_n : pos_m;
        neg_m = c2 ? ctx->m_neg_lam2_n : neg_m;
    }
    uint64_t neg_y = p - *my;
    int flip_y = (*my > neg_y);
    *my = flip_y ? neg_y : *my;
    uint64_t mult_n = flip_y ? neg_m : pos_m;
    *ca = mont_mul(*ca, mult_n, n, ninv);
    *cb = mont_mul(*cb, mult_n, n, ninv);
}

static int uf_find(multi_uf_state *uf, int x, uint64_t n, uint64_t *out_u, uint64_t *out_v) {
    if (uf->parent[x] == x) {
        *out_u = 1; *out_v = 0;
        return x;
    }
    uint64_t pu, pv;
    int r = uf_find(uf, uf->parent[x], n, &pu, &pv);
    uint64_t nu = mulmod_slow(uf->uf_u[x], pu, n);
    uint64_t nv = addmod(mulmod_slow(uf->uf_u[x], pv, n), uf->uf_v[x], n);
    uf->parent[x] = r;
    uf->uf_u[x] = nu;
    uf->uf_v[x] = nv;
    *out_u = nu;
    *out_v = nv;
    return r;
}

static int record_multi_collision(
    const worker_v2_ctx *ctx,
    int32_t j1, uint64_t a1, uint64_t b1,
    int32_t j2, uint64_t a2, uint64_t b2
) {
    multi_uf_state *uf = ctx->multi;
    uint64_t n = ctx->n, p = ctx->p, a_c = ctx->a;
    pthread_mutex_lock(&uf->uf_lock);
    if (uf->solved_cnt >= uf->K) {
        pthread_mutex_unlock(&uf->uf_lock);
        return 0;
    }
    /* Equation: b1*k_{j1} - b2*k_{j2} = a2 - a1 mod n */
    uint64_t rhs = submod(a2, a1, n);
    int r1 = -1, r2 = -1;
    uint64_t c1 = 0, c2 = 0;

    if (j1 >= 0 && b1 != 0) {
        uint64_t u1, v1;
        int root1 = uf_find(uf, j1, n, &u1, &v1);
        if (uf->solved[root1]) {
            uint64_t kj1 = addmod(mulmod_slow(u1, uf->out_ks[root1], n), v1, n);
            rhs = submod(rhs, mulmod_slow(b1, kj1, n), n);
        } else {
            r1 = root1;
            c1 = mulmod_slow(b1, u1, n);
            rhs = submod(rhs, mulmod_slow(b1, v1, n), n);
        }
    }
    if (j2 >= 0 && b2 != 0) {
        uint64_t u2, v2;
        int root2 = uf_find(uf, j2, n, &u2, &v2);
        if (uf->solved[root2]) {
            uint64_t kj2 = addmod(mulmod_slow(u2, uf->out_ks[root2], n), v2, n);
            rhs = addmod(rhs, mulmod_slow(b2, kj2, n), n);
        } else {
            r2 = root2;
            c2 = submod(0, mulmod_slow(b2, u2, n), n); /* -b2*u2 */
            rhs = addmod(rhs, mulmod_slow(b2, v2, n), n);
        }
    }

    int redundant = 0;
    if (r1 >= 0 && r2 >= 0 && r1 == r2) {
        uint64_t c = addmod(c1, c2, n);
        if (c != 0) {
            uint64_t k_cand = mulmod_slow(rhs, invmod_odd(c, n), n);
            aff_pt chk = aff_mul_std(k_cand, ctx->G, a_c, p);
            if (!chk.inf && chk.x == uf->targets[r1].x && chk.y == uf->targets[r1].y) {
                uf->solved[r1] = 1;
                uf->out_ks[r1] = k_cand;
            } else {
                redundant = 1;
            }
        } else {
            redundant = 1;
        }
    } else if (r1 >= 0 && r2 < 0 && c1 != 0) {
        uint64_t k_cand = mulmod_slow(rhs, invmod_odd(c1, n), n);
        aff_pt chk = aff_mul_std(k_cand, ctx->G, a_c, p);
        if (!chk.inf && chk.x == uf->targets[r1].x && chk.y == uf->targets[r1].y) {
            uf->solved[r1] = 1;
            uf->out_ks[r1] = k_cand;
        } else {
            redundant = 1;
        }
    } else if (r2 >= 0 && r1 < 0 && c2 != 0) {
        uint64_t k_cand = mulmod_slow(rhs, invmod_odd(c2, n), n);
        aff_pt chk = aff_mul_std(k_cand, ctx->G, a_c, p);
        if (!chk.inf && chk.x == uf->targets[r2].x && chk.y == uf->targets[r2].y) {
            uf->solved[r2] = 1;
            uf->out_ks[r2] = k_cand;
        } else {
            redundant = 1;
        }
    } else if (r1 >= 0 && r2 >= 0 && c1 != 0 && c2 != 0) {
        uint64_t inv2 = invmod_odd(c2, n);
        uf->parent[r2] = r1;
        uf->uf_u[r2] = submod(0, mulmod_slow(c1, inv2, n), n);
        uf->uf_v[r2] = mulmod_slow(rhs, inv2, n);
    } else {
        redundant = 1;
    }

    int cnt = 0;
    for (int i = 0; i < uf->K; ++i) {
        uint64_t ui, vi;
        int rt = uf_find(uf, i, n, &ui, &vi);
        if (uf->solved[rt]) {
            if (!uf->solved[i]) {
                uf->solved[i] = 1;
                uf->out_ks[i] = addmod(mulmod_slow(ui, uf->out_ks[rt], n), vi, n);
            }
            cnt++;
        }
    }
    uf->solved_cnt = cnt;
    if (cnt >= uf->K) {
        ctx->shared->stop_flag = 1;
    }
    pthread_mutex_unlock(&uf->uf_lock);
    return redundant;
}

static void init_walk_v2(
    const worker_v2_ctx *ctx, uint64_t *rng,
    uint64_t *mx, uint64_t *my, int *inf, uint64_t *ca, uint64_t *cb, int32_t *kid, uint64_t *stale
) {
    uint64_t p = ctx->p, pinv = ctx->pinv, R2 = ctx->R2, n = ctx->n, ninv = ctx->ninv, nR2 = ctx->nR2, a_c = ctx->a;
    uint64_t ca_std = (splitmix64(rng) % (n - 1)) + 1;
    if (ctx->multi == NULL) {
        *kid = 0;
        uint64_t cb_std = (splitmix64(rng) % (n - 1)) + 1;
        aff_pt pt = aff_add_std(aff_mul_std(ca_std, ctx->G, a_c, p), aff_mul_std(cb_std, ctx->R, a_c, p), a_c, p);
        *inf = pt.inf;
        *ca = mont_mul(ca_std, nR2, n, ninv);
        *cb = mont_mul(cb_std, nR2, n, ninv);
        if (!pt.inf) {
            *mx = mont_mul(pt.x, R2, p, pinv);
            *my = mont_mul(pt.y, R2, p, pinv);
            canon_mont_v2(ctx, mx, my, ca, cb);
        }
    } else {
        multi_uf_state *uf = ctx->multi;
        uint64_t pick = splitmix64(rng);
        int K = uf->K;
        int32_t kpick = -1;
        if ((pick & 3ULL) != 0) {
            int start = (int)((pick >> 2) % (uint64_t)K);
            for (int off = 0; off < K; ++off) {
                int cand = (start + off) % K;
                if (!uf->solved[cand]) { kpick = cand; break; }
            }
        }
        *kid = kpick;
        if (kpick < 0) {
            *ca = mont_mul(ca_std, nR2, n, ninv);
            *cb = 0;
            aff_pt pt = aff_mul_std(ca_std, ctx->G, a_c, p);
            *inf = pt.inf;
            if (!pt.inf) {
                *mx = mont_mul(pt.x, R2, p, pinv);
                *my = mont_mul(pt.y, R2, p, pinv);
                canon_mont_v2(ctx, mx, my, ca, cb);
            }
        } else {
            *ca = mont_mul(ca_std, nR2, n, ninv);
            *cb = ctx->m1_n; /* 1 in Montgomery mod n */
            aff_pt pt = aff_add_std(aff_mul_std(ca_std, ctx->G, a_c, p), uf->targets[kpick], a_c, p);
            *inf = pt.inf;
            if (!pt.inf) {
                *mx = mont_mul(pt.x, R2, p, pinv);
                *my = mont_mul(pt.y, R2, p, pinv);
                canon_mont_v2(ctx, mx, my, ca, cb);
            }
        }
    }
    *stale = 0;
}

static void *worker_v2_thread(void *arg) {
    worker_v2_ctx *ctx = (worker_v2_ctx *)arg;
    dp_shared_v2 *sh = ctx->shared;
    uint64_t p = ctx->p, pinv = ctx->pinv, R3 = ctx->R3, n = ctx->n, a_c = ctx->a;

    uint64_t mx[V2_BATCH], my[V2_BATCH], ca[V2_BATCH], cb[V2_BATCH], stale[V2_BATCH];
    uint64_t p1[V2_BATCH], p2[V2_BATCH];
    int inf[V2_BATCH];
    int32_t kid[V2_BATCH];
    int part[V2_BATCH], bad[V2_BATCH];
    uint64_t dx[V2_BATCH], pref[V2_BATCH], inv_dx[V2_BATCH];

    uint64_t rng = ctx->seed;
    for (int w = 0; w < V2_BATCH; ++w) {
        init_walk_v2(ctx, &rng, &mx[w], &my[w], &inf[w], &ca[w], &cb[w], &kid[w], &stale[w]);
        p1[w] = UINT64_MAX;
        p2[w] = UINT64_MAX;
    }

    uint64_t local_ops = 0;
    while (!sh->stop_flag && (ctx->max_ops == 0 || local_ops < ctx->max_ops)) {
        for (int w = 0; w < V2_BATCH; ++w) {
            if (inf[w] || stale[w] > ctx->max_stale || mx[w] == p2[w]) {
                init_walk_v2(ctx, &rng, &mx[w], &my[w], &inf[w], &ca[w], &cb[w], &kid[w], &stale[w]);
                p1[w] = UINT64_MAX;
                p2[w] = UINT64_MAX;
            }
            if (!inf[w] && (mx[w] & ctx->dp_mask) == 0) {
                uint64_t hx = mx[w] * 0xff51afd7ed558ccdULL;
                hx ^= hx >> 33;
                size_t idx = (size_t)hx & sh->mask;
                size_t shard = (idx >> 5) & (DP_SHARDS - 1);
                pthread_mutex_lock(&sh->locks[shard]);
                /* Linear probe strictly within shard slice (32 slots per shard) for single-lock safety */
                size_t base = idx & ~((size_t)31);
                size_t off = idx & 31;
                int handled = 0;
                for (size_t probe = 0; probe < 32; ++probe) {
                    size_t slot = base + ((off + probe) & 31);
                    if (!sh->tab[slot].used) {
                        sh->tab[slot].used = 1;
                        sh->tab[slot].x = mx[w];
                        sh->tab[slot].y = my[w];
                        sh->tab[slot].a = mont_mul(ca[w], 1, n, ctx->ninv);
                        sh->tab[slot].b = mont_mul(cb[w], 1, n, ctx->ninv);
                        sh->tab[slot].key_id = kid[w];
                        handled = 1;
                        break;
                    }
                    if (sh->tab[slot].x == mx[w] && sh->tab[slot].y == my[w]) {
                        uint64_t oa = sh->tab[slot].a;
                        uint64_t ob = sh->tab[slot].b;
                        int32_t okid = sh->tab[slot].key_id;
                        pthread_mutex_unlock(&sh->locks[shard]);
                        handled = 2;
                        uint64_t ca_std = mont_mul(ca[w], 1, n, ctx->ninv);
                        uint64_t cb_std = mont_mul(cb[w], 1, n, ctx->ninv);
                        if (ctx->multi == NULL) {
                            uint64_t db = submod(cb_std, ob, n);
                            if (db != 0) {
                                uint64_t da = submod(oa, ca_std, n);
                                uint64_t k_cand = mulmod_slow(da, invmod_odd(db, n), n);
                                if (k_cand > 0) {
                                    aff_pt chk = aff_mul_std(k_cand, ctx->G, a_c, p);
                                    if (!chk.inf && chk.x == ctx->R.x && chk.y == ctx->R.y) {
                                        sh->found_k = k_cand;
                                        sh->stop_flag = 1;
                                    }
                                }
                            } else {
                                init_walk_v2(ctx, &rng, &mx[w], &my[w], &inf[w], &ca[w], &cb[w], &kid[w], &stale[w]);
                                p1[w] = UINT64_MAX; p2[w] = UINT64_MAX;
                            }
                        } else {
                            int red = record_multi_collision(ctx, kid[w], ca_std, cb_std, okid, oa, ob);
                            if (red || (kid[w] >= 0 && ctx->multi->solved[kid[w]])) {
                                init_walk_v2(ctx, &rng, &mx[w], &my[w], &inf[w], &ca[w], &cb[w], &kid[w], &stale[w]);
                                p1[w] = UINT64_MAX; p2[w] = UINT64_MAX;
                            }
                        }
                        break;
                    }
                }
                if (handled < 2) pthread_mutex_unlock(&sh->locks[shard]);
                if (sh->stop_flag) break;
            }
            part[w] = (int)((mx[w] * 0x9e3779b97f4a7c15ULL >> 54) & (V2_PARTS - 1));
            uint64_t sx = ctx->step_mx[part[w]];
            if (inf[w] || mx[w] == sx) {
                bad[w] = 1;
                dx[w] = 1;
            } else {
                bad[w] = 0;
                dx[w] = submod(sx, mx[w], p);
            }
        }
        if (sh->stop_flag) break;

        /* Montgomery simultaneous batch inversion staying 100% in Montgomery form */
        pref[0] = dx[0];
        for (int w = 1; w < V2_BATCH; ++w) {
            pref[w] = mont_mul(pref[w - 1], dx[w], p, pinv);
        }
        uint64_t inv_all = mont_mul(invmod_odd(pref[V2_BATCH - 1], p), R3, p, pinv);
        for (int w = V2_BATCH - 1; w > 0; --w) {
            inv_dx[w] = mont_mul(inv_all, pref[w - 1], p, pinv);
            inv_all = mont_mul(inv_all, dx[w], p, pinv);
        }
        inv_dx[0] = inv_all;

        for (int w = 0; w < V2_BATCH; ++w) {
            p2[w] = p1[w];
            p1[w] = mx[w];
            int idx = part[w];
            uint64_t sx = ctx->step_mx[idx];
            uint64_t sy = ctx->step_my[idx];
            if (bad[w]) {
                aff_pt cur_s = inf[w] ? (aff_pt){1, 0, 0} : (aff_pt){0, mont_mul(mx[w], 1, p, pinv), mont_mul(my[w], 1, p, pinv)};
                aff_pt st_s = {0, mont_mul(sx, 1, p, pinv), mont_mul(sy, 1, p, pinv)};
                aff_pt res = aff_add_std(cur_s, st_s, a_c, p);
                inf[w] = res.inf;
                if (!res.inf) {
                    mx[w] = mont_mul(res.x, ctx->R2, p, pinv);
                    my[w] = mont_mul(res.y, ctx->R2, p, pinv);
                }
            } else {
                uint64_t lam = mont_mul(submod(sy, my[w], p), inv_dx[w], p, pinv);
                uint64_t nx = submod(submod(mont_mul(lam, lam, p, pinv), mx[w], p), sx, p);
                uint64_t ny = submod(mont_mul(lam, submod(mx[w], nx, p), p, pinv), my[w], p);
                mx[w] = nx;
                my[w] = ny;
                inf[w] = 0;
            }
            ca[w] = addmod(ca[w], ctx->step_ca[idx], n);
            if (!inf[w]) {
                canon_mont_v2(ctx, &mx[w], &my[w], &ca[w], &cb[w]);
            }
            stale[w]++;
        }
        local_ops += V2_BATCH;
    }

    __sync_fetch_and_add(&sh->total_ops, local_ops);
    return NULL;
}

static void setup_ctx_common(
    worker_v2_ctx *base,
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy, uint64_t rx, uint64_t ry,
    uint64_t seed, int num_threads, int k_mult, dp_shared_v2 *sh
) {
    base->p = p; base->a = a; base->b = b; base->n = n;
    base->pinv = compute_pinv(p);
    uint64_t R1 = (uint64_t)((((__uint128_t)1 << 64)) % p);
    base->R2 = mulmod_slow(R1, R1, p);
    base->R3 = mulmod_slow(base->R2, R1, p);
    base->ninv = compute_pinv(n);
    uint64_t nR1 = (uint64_t)((((__uint128_t)1 << 64)) % n);
    base->nR2 = mulmod_slow(nR1, nR1, n);
    base->m1_n = nR1;
    base->m_neg1_n = n - nR1;
    base->G = (aff_pt){0, gx % p, gy % p};
    base->R = (aff_pt){0, rx % p, ry % p};
    base->G_mont = (aff_pt){0, mont_mul(base->G.x, base->R2, p, base->pinv), mont_mul(base->G.y, base->R2, p, base->pinv)};

    base->glv_enabled = 0;
    base->omega_m = base->omega2_m = base->R2;
    base->lam_std = base->lam2_std = 1;
    base->m_lam_n = base->m1_n;
    base->m_neg_lam_n = base->m_neg1_n;
    base->m_lam2_n = base->m1_n;
    base->m_neg_lam2_n = base->m_neg1_n;
    if (a == 0 && (p % 3 == 1) && n > 3 && ((n - 1) % 3 == 0)) {
        uint64_t g = 2, omega = 1;
        while (1) {
            omega = powmod_slow(g, (p - 1) / 3, p);
            if (omega != 1) break;
            g++;
        }
        uint64_t omega2 = mulmod_slow(omega, omega, p);
        aff_pt phi_G = {0, mulmod_slow(omega, base->G.x, p), base->G.y};
        uint64_t gn = 2, lam = 1;
        while (1) {
            lam = powmod_slow(gn, (n - 1) / 3, n);
            if (lam != 1) break;
            gn++;
        }
        aff_pt test_pt = aff_mul_std(lam, base->G, a, p);
        if (test_pt.inf || test_pt.x != phi_G.x || test_pt.y != phi_G.y) {
            lam = submod(n - 1, lam, n);
        }
        base->lam_std = lam;
        base->lam2_std = mulmod_slow(lam, lam, n);
        base->m_lam_n = mont_mul(base->lam_std, base->nR2, n, base->ninv);
        base->m_neg_lam_n = n - base->m_lam_n;
        base->m_lam2_n = mont_mul(base->lam2_std, base->nR2, n, base->ninv);
        base->m_neg_lam2_n = n - base->m_lam2_n;
        base->omega_m = mont_mul(omega, base->R2, p, base->pinv);
        base->omega2_m = mont_mul(omega2, base->R2, p, base->pinv);
        base->glv_enabled = 1;
    }

    int n_bits = 64 - __builtin_clzll(n);
    int dp_bits = (n_bits <= 16) ? 0 : (n_bits / 4 - 2);
    if (dp_bits < 0) dp_bits = 0;
    if (dp_bits > 13) dp_bits = 13;
    base->dp_mask = (dp_bits == 0) ? 0ULL : ((1ULL << dp_bits) - 1ULL);
    base->max_stale = (dp_bits == 0) ? 128ULL : (6ULL << dp_bits);

    /* Generate 1024 G-only steps (32 + 32 batched in Montgomery domain mod p and mod n) */
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;
    aff_pt A_pts[32], B_pts[32];
    uint64_t A_ca[32], B_ca[32];
    for (int i = 0; i < 32; ++i) {
        A_ca[i] = (splitmix64(&rng) % (n - 1)) + 1;
        A_pts[i] = aff_mul_std(A_ca[i], base->G, a, p);
        B_ca[i] = (splitmix64(&rng) % (n - 1)) + 1;
        B_pts[i] = aff_mul_std(B_ca[i], base->G, a, p);
    }
    for (int i = 0; i < 32; ++i) {
        for (int j = 0; j < 32; ++j) {
            aff_pt sp_pt = aff_add_std(A_pts[i], B_pts[j], a, p);
            if (sp_pt.inf) sp_pt = base->G;
            int idx = i * 32 + j;
            uint64_t sca = addmod(A_ca[i], B_ca[j], n);
            base->step_ca[idx] = mont_mul(sca, base->nR2, n, base->ninv);
            base->step_mx[idx] = mont_mul(sp_pt.x, base->R2, p, base->pinv);
            base->step_my[idx] = mont_mul(sp_pt.y, base->R2, p, base->pinv);
        }
    }

    double sym = base->glv_enabled ? 6.0 : 2.0;
    double exp_steps = sqrt(3.141592653589793 * (double)n * (double)k_mult / (2.0 * sym));
    size_t exp_dps = (size_t)(exp_steps / (double)(1ULL << dp_bits)) + 256;
    size_t cap = 4096;
    while (cap < exp_dps * 8) cap <<= 1;
    if (cap > (1ULL << 23)) cap = (1ULL << 23);

    sh->tab = (dp_slot_v2 *)calloc(cap, sizeof(dp_slot_v2));
    sh->mask = cap - 1;
    sh->count = 0;
    for (int s = 0; s < DP_SHARDS; ++s) pthread_mutex_init(&sh->locks[s], NULL);
    sh->stop_flag = 0;
    sh->found_k = 0;
    sh->total_ops = 0;
    (void)num_threads;
}

uint64_t pollard_rho_glv6_v2_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy,
    uint64_t rx, uint64_t ry,
    uint64_t seed, int num_threads, uint64_t max_ops, uint64_t *out_ops
) {
    if ((gx % p) == (rx % p)) {
        *out_ops = 1;
        return ((gy % p) == (ry % p)) ? 1 : (n - 1);
    }
    dp_shared_v2 sh;
    worker_v2_ctx base;
    memset(&base, 0, sizeof(base));
    setup_ctx_common(&base, p, a, b, n, gx, gy, rx, ry, seed, num_threads, 1, &sh);
    base.shared = &sh;
    base.multi = NULL;

    if (num_threads < 1) num_threads = 1;
    if (num_threads > 16) num_threads = 16;

    pthread_t threads[16];
    worker_v2_ctx ctxs[16];
    for (int t = 0; t < num_threads; ++t) {
        ctxs[t] = base;
        ctxs[t].seed = seed + (uint64_t)(t + 1) * 0x517cc1b727220a95ULL;
        ctxs[t].max_ops = (max_ops == 0) ? 0 : (max_ops / (uint64_t)num_threads + V2_BATCH);
    }

    if (num_threads == 1) {
        worker_v2_thread(&ctxs[0]);
    } else {
        for (int t = 0; t < num_threads; ++t) pthread_create(&threads[t], NULL, worker_v2_thread, &ctxs[t]);
        for (int t = 0; t < num_threads; ++t) pthread_join(threads[t], NULL);
    }

    for (int s = 0; s < DP_SHARDS; ++s) pthread_mutex_destroy(&sh.locks[s]);
    free(sh.tab);
    *out_ops = sh.total_ops;
    return sh.found_k;
}

int pollard_rho_glv6_multi_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy,
    int K, const uint64_t *rx_arr, const uint64_t *ry_arr,
    uint64_t *out_ks,
    uint64_t seed, int num_threads, uint64_t max_ops, uint64_t *out_ops
) {
    aff_pt *targs = (aff_pt *)malloc((size_t)K * sizeof(aff_pt));
    for (int i = 0; i < K; ++i) targs[i] = (aff_pt){0, rx_arr[i] % p, ry_arr[i] % p};

    multi_uf_state uf;
    uf.K = K;
    uf.targets = targs;
    uf.out_ks = out_ks;
    uf.solved = (int *)calloc((size_t)K, sizeof(int));
    uf.parent = (int *)malloc((size_t)K * sizeof(int));
    uf.uf_u = (uint64_t *)malloc((size_t)K * sizeof(uint64_t));
    uf.uf_v = (uint64_t *)malloc((size_t)K * sizeof(uint64_t));
    for (int i = 0; i < K; ++i) { uf.parent[i] = i; uf.uf_u[i] = 1; uf.uf_v[i] = 0; }
    uf.solved_cnt = 0;
    pthread_mutex_init(&uf.uf_lock, NULL);

    dp_shared_v2 sh;
    worker_v2_ctx base;
    memset(&base, 0, sizeof(base));
    setup_ctx_common(&base, p, a, b, n, gx, gy, rx_arr[0], ry_arr[0], seed, num_threads, K, &sh);
    base.shared = &sh;
    base.multi = &uf;

    if (num_threads < 1) num_threads = 1;
    if (num_threads > 16) num_threads = 16;

    pthread_t threads[16];
    worker_v2_ctx ctxs[16];
    for (int t = 0; t < num_threads; ++t) {
        ctxs[t] = base;
        ctxs[t].seed = seed + (uint64_t)(t + 1) * 0x517cc1b727220a95ULL;
        ctxs[t].max_ops = (max_ops == 0) ? 0 : (max_ops / (uint64_t)num_threads + V2_BATCH);
    }

    if (num_threads == 1) {
        worker_v2_thread(&ctxs[0]);
    } else {
        for (int t = 0; t < num_threads; ++t) pthread_create(&threads[t], NULL, worker_v2_thread, &ctxs[t]);
        for (int t = 0; t < num_threads; ++t) pthread_join(threads[t], NULL);
    }

    int solved_cnt = uf.solved_cnt;
    pthread_mutex_destroy(&uf.uf_lock);
    free(targs); free(uf.solved); free(uf.parent); free(uf.uf_u); free(uf.uf_v);
    for (int s = 0; s < DP_SHARDS; ++s) pthread_mutex_destroy(&sh.locks[s]);
    free(sh.tab);
    *out_ops = sh.total_ops;
    return solved_cnt;
}
