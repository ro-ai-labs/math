/* Clean, blinded Short-Weierstrass EC baseline library for toy ECDLP benchmarks.
 * Provides:
 *   - exhaustive_ecdlp_c: sequential cur += G (mixed Jacobian-affine), strict blinding
 *   - pollard_rho_ecdlp_c: deterministic 16-branch r-adding walk with Brent cycle detection
 * Supports primes p < 2^62 via __uint128_t arithmetic.
 */
#include <stdint.h>
#include <stddef.h>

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

static uint64_t invmod(uint64_t a, uint64_t p) {
    /* Extended Euclidean algorithm for p > 2, 0 < a < p */
    if (a == 0) return 0;
    int64_t t = 0, newt = 1;
    uint64_t r = p, newr = a;
    while (newr != 0) {
        uint64_t q = r / newr;
        int64_t tmp_t = t - (int64_t)q * newt;
        t = newt;
        newt = tmp_t;
        uint64_t tmp_r = r - q * newr;
        r = newr;
        newr = tmp_r;
    }
    if (r > 1) return 0;
    if (t < 0) return (uint64_t)(t + (int64_t)p);
    return (uint64_t)t;
}

typedef struct {
    uint64_t X, Y, Z;
} jac_pt;

static void jac_double(jac_pt *out, const jac_pt *pt, uint64_t a, uint64_t p) {
    if (pt->Z == 0 || pt->Y == 0) {
        out->X = 0; out->Y = 1; out->Z = 0;
        return;
    }
    uint64_t xx = mulmod(pt->X, pt->X, p);
    uint64_t yy = mulmod(pt->Y, pt->Y, p);
    uint64_t yyyy = mulmod(yy, yy, p);
    uint64_t zz = mulmod(pt->Z, pt->Z, p);
    /* S = 4*X*Y^2 */
    uint64_t s = mulmod(4, mulmod(pt->X, yy, p), p);
    /* M = 3*X^2 + a*Z^4 */
    uint64_t m = mulmod(3, xx, p);
    if (a != 0) {
        uint64_t z4 = mulmod(zz, zz, p);
        m = addmod(m, mulmod(a, z4, p), p);
    }
    /* X3 = M^2 - 2*S */
    uint64_t x3 = submod(mulmod(m, m, p), addmod(s, s, p), p);
    /* Y3 = M*(S - X3) - 8*Y^4 */
    uint64_t y3 = submod(mulmod(m, submod(s, x3, p), p), mulmod(8, yyyy, p), p);
    /* Z3 = 2*Y*Z */
    uint64_t z3 = mulmod(2, mulmod(pt->Y, pt->Z, p), p);
    out->X = x3; out->Y = y3; out->Z = z3;
}

static void jac_add_mixed(jac_pt *out, const jac_pt *pt, uint64_t gx, uint64_t gy, uint64_t a, uint64_t p) {
    if (pt->Z == 0) {
        out->X = gx; out->Y = gy; out->Z = 1;
        return;
    }
    uint64_t z1z1 = mulmod(pt->Z, pt->Z, p);
    uint64_t u2 = mulmod(gx, z1z1, p);
    uint64_t s2 = mulmod(gy, mulmod(pt->Z, z1z1, p), p);
    uint64_t h = submod(u2, pt->X, p);
    uint64_t r = submod(s2, pt->Y, p);
    if (h == 0) {
        if (r == 0) {
            jac_double(out, pt, a, p);
        } else {
            out->X = 0; out->Y = 1; out->Z = 0;
        }
        return;
    }
    uint64_t hh = mulmod(h, h, p);
    uint64_t hhh = mulmod(h, hh, p);
    uint64_t v = mulmod(pt->X, hh, p);
    uint64_t x3 = submod(submod(mulmod(r, r, p), hhh, p), addmod(v, v, p), p);
    uint64_t y3 = submod(mulmod(r, submod(v, x3, p), p), mulmod(pt->Y, hhh, p), p);
    uint64_t z3 = mulmod(pt->Z, h, p);
    out->X = x3; out->Y = y3; out->Z = z3;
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
        if (addmod(P.y, Q.y, p) == 0) {
            return (aff_pt){1, 0, 0};
        }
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

static aff_pt aff_mul(uint64_t k, aff_pt P, uint64_t a, uint64_t p) {
    aff_pt res = {1, 0, 0};
    aff_pt cur = P;
    while (k > 0) {
        if (k & 1ULL) res = aff_add(res, cur, a, p);
        cur = aff_add(cur, cur, a, p);
        k >>= 1;
    }
    return res;
}

/* Exhaustive search baseline: checks k = 1..limit-1.
 * Returns recovered k (>= 1) or 0 if not found within max_ops.
 */
uint64_t exhaustive_ecdlp_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy,
    uint64_t rx, uint64_t ry,
    uint64_t max_ops,
    uint64_t *out_ops
) {
    (void)b;
    uint64_t limit = (max_ops > 0 && max_ops < n) ? max_ops : (n - 1);
    jac_pt cur = {gx % p, gy % p, 1};
    jac_pt nxt;
    rx %= p; ry %= p;
    for (uint64_t k = 1; k <= limit; ++k) {
        if (cur.Z != 0) {
            uint64_t z2 = mulmod(cur.Z, cur.Z, p);
            if (cur.X == mulmod(rx, z2, p)) {
                uint64_t z3 = mulmod(cur.Z, z2, p);
                if (cur.Y == mulmod(ry, z3, p)) {
                    *out_ops = k - 1; /* number of additions performed; k=1 requires 0 adds */
                    return k;
                }
            }
        }
        if (k == limit) break;
        jac_add_mixed(&nxt, &cur, gx, gy, a, p);
        cur = nxt;
    }
    *out_ops = limit;
    return 0;
}

/* SplitMix64 for reproducible salted Pollard rho steps */
static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Pollard's rho (Brent cycle detection with r=16 r-adding walk) baseline.
 * Returns recovered k (1..n-1) or 0 if budget exhausted.
 */
uint64_t pollard_rho_ecdlp_c(
    uint64_t p, uint64_t a, uint64_t b, uint64_t n,
    uint64_t gx, uint64_t gy,
    uint64_t rx, uint64_t ry,
    uint64_t seed,
    uint64_t max_ops,
    uint64_t *out_ops
) {
    (void)b;
    aff_pt G = {0, gx % p, gy % p};
    aff_pt R = {0, rx % p, ry % p};
    uint64_t rng = seed ^ 0x123456789abcdef0ULL;
    if (rng == 0) rng = 1;
    uint64_t total_ops = 0;

    for (int attempt = 0; attempt < 16; ++attempt) {
        if (max_ops > 0 && total_ops >= max_ops) break;
        aff_pt step_pts[16];
        uint64_t step_ca[16], step_cb[16];
        for (int i = 0; i < 16; ++i) {
            uint64_t ca = (splitmix64(&rng) % (n - 1)) + 1;
            uint64_t cb = (splitmix64(&rng) % (n - 1)) + 1;
            step_ca[i] = ca;
            step_cb[i] = cb;
            step_pts[i] = aff_add(aff_mul(ca, G, a, p), aff_mul(cb, R, a, p), a, p);
        }
        uint64_t a_t = (splitmix64(&rng) % (n - 1)) + 1;
        uint64_t b_t = 0;
        aff_pt X_t = aff_mul(a_t, G, a, p);

        uint64_t a_h = a_t, b_h = b_t;
        aff_pt X_h = X_t;
        uint64_t power = 1, lam = 1;

        while (max_ops == 0 || total_ops < max_ops) {
            /* Advance hare */
            uint64_t idx = X_h.inf ? 0 : (X_h.x & 15ULL);
            X_h = aff_add(X_h, step_pts[idx], a, p);
            a_h = addmod(a_h, step_ca[idx], n);
            b_h = addmod(b_h, step_cb[idx], n);
            total_ops++;

            if (X_t.inf == X_h.inf && (X_t.inf || (X_t.x == X_h.x && X_t.y == X_h.y))) {
                uint64_t db = submod(b_h, b_t, n);
                if (db == 0) break; /* degenerate collision -> re-seed */
                uint64_t da = submod(a_t, a_h, n);
                uint64_t k_cand = mulmod(da, invmod(db, n), n);
                if (k_cand > 0) {
                    aff_pt chk = aff_mul(k_cand, G, a, p);
                    if (!chk.inf && chk.x == R.x && chk.y == R.y) {
                        *out_ops = total_ops;
                        return k_cand;
                    }
                }
                break;
            }
            if (lam == power) {
                X_t = X_h; a_t = a_h; b_t = b_h;
                power <<= 1;
                lam = 0;
            }
            lam++;
        }
    }
    *out_ops = total_ops;
    return 0;
}
