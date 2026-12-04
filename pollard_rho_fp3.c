/* Native C Pollard-rho (16-branch r-adding walk, Floyd cycle detection)
 * on E(F_{p^3}): y^2 = x^3 + b (b in F_{p^3}, irreducible z^3 + m0 = 0 mod p).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef __uint128_t u128;

typedef struct { uint64_t c0, c1, c2; } Fp3;
typedef struct { Fp3 x, y; int inf; } Pt;

static uint64_t P_MOD, M0_MOD; /* z^3 = -m0 mod p */

static inline uint64_t addm(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return s >= P_MOD ? s - P_MOD : s;
}
static inline uint64_t subm(uint64_t a, uint64_t b) {
    return a >= b ? a - b : a + P_MOD - b;
}
static inline uint64_t mulm(uint64_t a, uint64_t b) {
    return (uint64_t)(((u128)a * (u128)b) % P_MOD);
}
static uint64_t powm(uint64_t a, uint64_t e) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = mulm(r, a);
        e >>= 1;
        if (e) a = mulm(a, a);
    }
    return r;
}
static inline uint64_t invm(uint64_t a) { return powm(a, P_MOD - 2); }

static inline Fp3 f_add(Fp3 a, Fp3 b) {
    return (Fp3){addm(a.c0, b.c0), addm(a.c1, b.c1), addm(a.c2, b.c2)};
}
static inline Fp3 f_sub(Fp3 a, Fp3 b) {
    return (Fp3){subm(a.c0, b.c0), subm(a.c1, b.c1), subm(a.c2, b.c2)};
}
static inline Fp3 f_mul(Fp3 a, Fp3 b) {
    /* z^3 = -M0_MOD mod P_MOD */
    uint64_t neg_m0 = P_MOD - M0_MOD;
    uint64_t t0 = mulm(a.c0, b.c0);
    uint64_t t1 = addm(mulm(a.c0, b.c1), mulm(a.c1, b.c0));
    uint64_t t2 = addm(addm(mulm(a.c0, b.c2), mulm(a.c1, b.c1)), mulm(a.c2, b.c0));
    uint64_t t3 = addm(mulm(a.c1, b.c2), mulm(a.c2, b.c1));
    uint64_t t4 = mulm(a.c2, b.c2);
    return (Fp3){
        addm(t0, mulm(t3, neg_m0)),
        addm(t1, mulm(t4, neg_m0)),
        t2
    };
}
static inline Fp3 f_inv(Fp3 a) {
    /* Closed-form inverse in F_p[z]/(z^3 + m0):
     * Norm N(a) = c0^3 - m0*c1^3 + m0^2*c2^3 + 3*m0*c0*c1*c2
     * Adj(a) = (c0^2 + m0*c1*c2) + (m0*c2^2 - c0*c1)*z + (c1^2 - c0*c2)*z^2
     * Wait: check with z^3 = -m0 => a * adj(a):
     *   coeff of z^0: c0*(c0^2 + m0*c1*c2) - m0*(c1*(c1^2 - c0*c2) + c2*(m0*c2^2 - c0*c1))
     *               = c0^3 - m0*c1^3 - m0^2*c2^3 + 3*m0*c0*c1*c2 ... wait: let's check sign of c2^3:
     *   -m0 * c2 * (m0*c2^2) = -m0^2*c2^3! Let's compute N directly as f_mul(a, adj).c0!
     */
    uint64_t a0 = a.c0, a1 = a.c1, a2 = a.c2;
    Fp3 adj = {
        addm(mulm(a0, a0), mulm(M0_MOD, mulm(a1, a2))),
        subm(0, addm(mulm(M0_MOD, mulm(a2, a2)), mulm(a0, a1))),
        subm(mulm(a1, a1), mulm(a0, a2))
    };
    Fp3 prod = f_mul(a, adj);
    uint64_t inv_n = invm(prod.c0);
    return (Fp3){mulm(adj.c0, inv_n), mulm(adj.c1, inv_n), mulm(adj.c2, inv_n)};
}
static inline int f_eq(Fp3 a, Fp3 b) {
    return a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2;
}
static inline int f_zero(Fp3 a) {
    return a.c0 == 0 && a.c1 == 0 && a.c2 == 0;
}

static Pt pt_add(Pt P, Pt Q) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    Fp3 lam;
    if (f_eq(P.x, Q.x)) {
        if (f_zero(f_add(P.y, Q.y))) return (Pt){{0,0,0},{0,0,0},1};
        Fp3 x2 = f_mul(P.x, P.x);
        Fp3 num = {mulm(x2.c0, 3), mulm(x2.c1, 3), mulm(x2.c2, 3)};
        Fp3 den = {addm(P.y.c0, P.y.c0), addm(P.y.c1, P.y.c1), addm(P.y.c2, P.y.c2)};
        lam = f_mul(num, f_inv(den));
    } else {
        lam = f_mul(f_sub(Q.y, P.y), f_inv(f_sub(Q.x, P.x)));
    }
    Fp3 x3 = f_sub(f_sub(f_mul(lam, lam), P.x), Q.x);
    Fp3 y3 = f_sub(f_mul(lam, f_sub(P.x, x3)), P.y);
    return (Pt){x3, y3, 0};
}

static Pt pt_mul(uint64_t k, Pt P) {
    Pt acc = {{0,0,0},{0,0,0},1};
    Pt base = P;
    while (k) {
        if (k & 1) acc = pt_add(acc, base);
        k >>= 1;
        if (k) base = pt_add(base, base);
    }
    return acc;
}

static uint64_t inv_mod_n(uint64_t a, uint64_t n) {
    /* Extended Euclidean algorithm for a^-1 mod n */
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)n, newr = (int64_t)(a % n);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)n;
    return (uint64_t)t;
}

/* Exposed C entry point: returns recovered scalar k (0 on failure), writes steps & seconds */
uint64_t pollard_rho_fp3(
    uint64_t p, uint64_t m0, uint64_t n,
    uint64_t gx0, uint64_t gx1, uint64_t gx2,
    uint64_t gy0, uint64_t gy1, uint64_t gy2,
    uint64_t qx0, uint64_t qx1, uint64_t qx2,
    uint64_t qy0, uint64_t qy1, uint64_t qy2,
    uint64_t seed, uint64_t *out_steps
) {
    P_MOD = p;
    M0_MOD = m0;
    Pt G = {{gx0, gx1, gx2}, {gy0, gy1, gy2}, 0};
    Pt Q = {{qx0, qx1, qx2}, {qy0, qy1, qy2}, 0};

    /* 16 precomputed r-adding walk steps R_i = u_i*G + v_i*Q */
    uint64_t u[16], v[16];
    Pt R[16];
    uint64_t st = seed ^ 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 16; ++i) {
        st = st * 6364136223846793005ULL + 1442695040888963407ULL;
        u[i] = (st % (n - 1)) + 1;
        st = st * 6364136223846793005ULL + 1442695040888963407ULL;
        v[i] = (st % (n - 1)) + 1;
        R[i] = pt_add(pt_mul(u[i], G), pt_mul(v[i], Q));
    }

    uint64_t a1 = 1, b1 = 0, a2 = 1, b2 = 0;
    Pt X1 = G, X2 = G;
    uint64_t steps = 0;
    for (;;) {
        int h1 = (int)((X1.x.c0 ^ (X1.x.c1 * 31) ^ (X1.x.c2 * 131)) & 15);
        X1 = pt_add(X1, R[h1]);
        a1 = (a1 + u[h1]) % n;
        b1 = (b1 + v[h1]) % n;

        for (int t = 0; t < 2; ++t) {
            int h2 = (int)((X2.x.c0 ^ (X2.x.c1 * 31) ^ (X2.x.c2 * 131)) & 15);
            X2 = pt_add(X2, R[h2]);
            a2 = (a2 + u[h2]) % n;
            b2 = (b2 + v[h2]) % n;
        }
        steps++;
        if (X1.inf == X2.inf && (X1.inf || (f_eq(X1.x, X2.x) && f_eq(X1.y, X2.y)))) {
            uint64_t db = (b1 >= b2) ? (b1 - b2) : (b1 + n - b2);
            if (db == 0) { *out_steps = steps; return 0; }
            uint64_t da = (a2 >= a1) ? (a2 - a1) : (a2 + n - a1);
            *out_steps = steps;
            return (uint64_t)(((u128)da * (u128)inv_mod_n(db, n)) % n);
        }
    }
}
