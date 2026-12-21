"""Paper 08. Integral modular symbols, cyclotomic twists and local Darmon integrals.

The two global curves have levels 14 and 11. The algebraic candidates are
checked independently of their finite-precision matches with local points.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any

from . import modular_tower as mt
from .sczech_measures import classical_symbol, certify_measure_lift


# ==============================================================================
# 1. Exact p-adic arithmetic, Tate q_E & L-invariant, and Q_p(sqrt(D)) algebra
# ==============================================================================

def padic_val(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def padic_log_unit(u: int, p: int, prec: int) -> int:
    """Exact log_p(u) mod p^prec for u in Z_p^x (p >= 3)."""
    assert u % p != 0
    guard = 4 + int(math.log(prec + 5, p)) + 2
    M = p ** (prec + guard)
    w = pow(u % M, p - 1, M)
    t = (w - 1) % M
    assert t % p == 0
    s = 0
    tk = t
    k = 1
    while True:
        vk = padic_val(k, p)
        if k - vk >= prec + guard:
            break
        pk = p ** vk
        assert tk % pk == 0
        term = ((tk // pk) * pow(k // pk, -1, M)) % M
        s = (s + term) % M if (k & 1) else (s - term) % M
        tk = (tk * t) % M
        k += 1
    return ((s * pow(p - 1, -1, M)) % M) % (p ** prec)


def weierstrass_invariants(a1: int, a2: int, a3: int, a4: int, a6: int) -> tuple[int, int, int, int, int, int]:
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2**3 + 36 * b2 * b4 - 216 * b6
    Delta = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    g = math.gcd(abs(c4**3), abs(Delta))
    return b2, c4, c6, Delta, (c4**3) // g, Delta // g


def padic_tate_q_and_L_inv(j_num: int, j_den: int, p: int, prec: int) -> tuple[int, int, int, int]:
    """Invert j(q) = E_4(q)^3 / Delta(q) p-adically to compute exact q_E = p^e * u_E and L_p(E) = log_p(u_E)/e."""
    v_num = padic_val(j_num, p)
    v_den = padic_val(j_den, p)
    e = v_den - v_num
    assert e > 0 and math.gcd(e, p) == 1
    K = (prec + 6) // e + 3

    E4 = [0] * (K + 1)
    E4[0] = 1
    for n in range(1, K + 1):
        E4[n] = 240 * sum(d**3 for d in range(1, n + 1) if n % d == 0)

    def pmul(A: list[int], B: list[int]) -> list[int]:
        out = [0] * (K + 1)
        for i, ai in enumerate(A):
            if ai == 0:
                continue
            for j in range(K + 1 - i):
                out[i + j] += ai * B[j]
        return out

    E4_3 = pmul(pmul(E4, E4), E4)
    ep = mt._euler_pentagonal(K)
    D2 = pmul(ep, ep)
    D4 = pmul(D2, D2)
    D8 = pmul(D4, D4)
    D24 = pmul(pmul(D8, D8), D8)
    invD = [0] * (K + 1)
    invD[0] = 1
    for n in range(1, K + 1):
        invD[n] = -sum(D24[k] * invD[n - k] for k in range(1, n + 1))
    J_ser = pmul(E4_3, invD)
    assert J_ser[0] == 1 and J_ser[1] == 744

    M = p ** (prec + e + 4)
    j_num_u = j_num // (p**v_num)
    j_den_u = j_den // (p**v_den)
    inv_j = ((p**e) * j_den_u * pow(j_num_u, -1, M)) % M

    q_val = inv_j
    for _ in range(K + 2):
        jq = 0
        qp = 1
        for c in J_ser:
            jq = (jq + c * qp) % M
            qp = (qp * q_val) % M
        q_new = (inv_j * jq) % M
        if q_new == q_val:
            break
        q_val = q_new

    assert q_val % (p**e) == 0 and (q_val // (p**e)) % p != 0
    u_E = (q_val // (p**e)) % (p ** (prec + 2))
    log_u = padic_log_unit(u_E, p, prec + 2)
    L_inv = (log_u * pow(e, -1, p**prec)) % (p**prec)
    return e, q_val % (p ** (prec + e)), u_E % (p**prec), L_inv


class QpQuad:
    """Exact arithmetic in O_{K_p}/p^prec = (Z/p^prec Z)[sqrt(D)] for inert p ((D/p) = -1)."""

    def __init__(self, p: int, D: int, prec: int):
        assert mt.kronecker_symbol(D, p) == -1
        self.p = p
        self.D = D
        self.prec = prec
        self.M = p**prec

    def add(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        M = self.M
        return ((x[0] + y[0]) % M, (x[1] + y[1]) % M)

    def sub(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        M = self.M
        return ((x[0] - y[0]) % M, (x[1] - y[1]) % M)

    def neg(self, x: tuple[int, int]) -> tuple[int, int]:
        M = self.M
        return ((-x[0]) % M, (-x[1]) % M)

    def mul(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        M = self.M
        return ((x[0] * y[0] + self.D * x[1] * y[1]) % M, (x[0] * y[1] + x[1] * y[0]) % M)

    def conj(self, x: tuple[int, int]) -> tuple[int, int]:
        return (x[0] % self.M, (-x[1]) % self.M)

    def scale(self, c: int, x: tuple[int, int]) -> tuple[int, int]:
        M = self.M
        return ((c * x[0]) % M, (c * x[1]) % M)

    def norm(self, x: tuple[int, int]) -> int:
        return (x[0] * x[0] - self.D * x[1] * x[1]) % self.M

    def inv(self, x: tuple[int, int]) -> tuple[int, int]:
        M = self.M
        nm = self.norm(x)
        assert nm % self.p != 0
        inv_nm = pow(nm, -1, M)
        return ((x[0] * inv_nm) % M, (-x[1] * inv_nm) % M)

    def pow(self, x: tuple[int, int], e: int) -> tuple[int, int]:
        if e < 0:
            x = self.inv(x)
            e = -e
        r = (1, 0)
        b = x
        while e > 0:
            if e & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            e >>= 1
        return r

    def div_p(self, x: tuple[int, int], vp_pow: int) -> tuple[int, int]:
        pk = self.p**vp_pow
        assert x[0] % pk == 0 and x[1] % pk == 0
        return (x[0] // pk, x[1] // pk)

    def exp_p(self, z: tuple[int, int]) -> tuple[int, int]:
        p = self.p
        assert z[0] % p == 0 and z[1] % p == 0
        guard = self.prec // (p - 1) + 4
        Qbig = QpQuad(p, self.D, self.prec + guard)
        Mb = Qbig.M
        res = (1, 0)
        zk = (1, 0)
        fact = 1
        k = 1
        while True:
            zk = Qbig.mul(zk, z)
            fact *= k
            vf = padic_val(fact, p)
            if k - vf >= self.prec + guard:
                break
            pf = p**vf
            assert zk[0] % pf == 0 and zk[1] % pf == 0
            inv_fu = pow(fact // pf, -1, Mb)
            res = Qbig.add(res, (((zk[0] // pf) * inv_fu) % Mb, ((zk[1] // pf) * inv_fu) % Mb))
            k += 1
        return (res[0] % self.M, res[1] % self.M)


class TateCurve:
    """Exact p-adic Tate uniformization Phi_Tate: K_p^x / q_E^Z -> E(K_p) for split multiplicative E."""

    def __init__(self, a1: int, a2: int, a3: int, a4: int, a6: int, p: int, prec: int):
        self.weier = (a1, a2, a3, a4, a6)
        self.p = p
        self.prec = prec
        self.M = p**prec
        b2, c4, c6, Delta, jn, jd = weierstrass_invariants(a1, a2, a3, a4, a6)
        self.b2, self.c4, self.c6, self.Delta = b2, c4, c6, Delta
        self.e, q_full, self.u_E, self.L_inv = padic_tate_q_and_L_inv(jn, jd, p, prec + 4)
        self.q = q_full % self.M

        nmax = prec // self.e + 3
        s1 = s3 = s5 = 0
        qn = self.q
        for n in range(1, nmax + 1):
            term = (qn * pow((1 - qn) % self.M, -1, self.M)) % self.M
            s1 = (s1 + n * term) % self.M
            s3 = (s3 + (n**3) * term) % self.M
            s5 = (s5 + (n**5) * term) % self.M
            qn = (qn * self.q) % self.M
        self.s1 = s1
        self.a4_q = (-5 * s3) % self.M
        self.a6_q = (-(5 * s3 + 7 * s5) * pow(12, -1, self.M)) % self.M
        c4_q = (1 - 48 * self.a4_q) % self.M
        c6_q = (-1 + 72 * self.a4_q - 864 * self.a6_q) % self.M

        u2 = ((c6 * c4_q) * pow((c4 * c6_q) % self.M, -1, self.M)) % self.M
        assert pow(u2 % p, (p - 1) // 2, p) == 1
        u = pow(u2 % p, (p + 1) // 4, p) if p % 4 == 3 else next(z for z in range(p) if (z * z - u2) % p == 0)
        mc = p
        while mc < self.M:
            mn = min(mc * mc, self.M)
            u = (u - (u * u - u2) * pow(2 * u, -1, mn)) % mn
            mc = mn
        assert (c4_q * pow(u, 4, self.M) - c4) % self.M == 0
        assert (c6_q * pow(u, 6, self.M) - c6) % self.M == 0
        inv2 = pow(2, -1, self.M)
        inv12 = pow(12, -1, self.M)
        self.u_iso = u
        self.s_iso = ((u - a1) * inv2) % self.M
        self.r_iso = ((u * u - b2) * inv12) % self.M
        self.t_iso = (-(a3 + self.r_iso * a1) * inv2) % self.M

    def tate_point(self, Kq: QpQuad, u_pt: tuple[int, int]) -> tuple[int, tuple[int, int], int, tuple[int, int], int]:
        """Map u_pt in O_{K_p}^x to (vx, x_scaled, vy, y_scaled, eff_prec) where x = x_scaled / p^vx."""
        p = Kq.p
        one = (1, 0)
        om_u = Kq.sub(one, u_pt)
        v = min(padic_val(om_u[0], p), padic_val(om_u[1], p))
        eff = Kq.prec - 3 * v
        assert eff >= 6
        Keff = QpQuad(p, Kq.D, eff)
        pv = p**v
        p2v = p ** (2 * v)
        p3v = p ** (3 * v)

        w = ((om_u[0] // pv) % Keff.M, (om_u[1] // pv) % Keff.M)
        inv_w = Keff.inv(w)
        inv_w2 = Keff.mul(inv_w, inv_w)
        inv_w3 = Keff.mul(inv_w2, inv_w)
        u_eff = (u_pt[0] % Keff.M, u_pt[1] % Keff.M)
        u_inv = Keff.inv(u_eff)

        X_sc = Keff.mul(u_eff, inv_w2)
        Y_sc = Keff.mul(Keff.mul(u_eff, u_eff), inv_w3)

        nmax = eff // self.e + 3
        qn = self.q % Keff.M
        X_rest = (0, 0)
        Y_rest = (0, 0)
        for _ in range(nmax):
            qu = Keff.scale(qn, u_eff)
            qui = Keff.scale(qn, u_inv)
            i1 = Keff.inv(Keff.sub(one, qu))
            i2 = Keff.inv(Keff.sub(one, qui))
            i1_2 = Keff.mul(i1, i1)
            i2_2 = Keff.mul(i2, i2)
            X_rest = Keff.add(X_rest, Keff.add(Keff.mul(qu, i1_2), Keff.mul(qui, i2_2)))
            Y_rest = Keff.add(Y_rest, Keff.sub(Keff.mul(Keff.mul(qu, qu), Keff.mul(i1_2, i1)), Keff.mul(qui, Keff.mul(i2_2, i2))))
            qn = (qn * self.q) % Keff.M

        X_rest = Keff.sub(X_rest, ((2 * self.s1) % Keff.M, 0))
        Y_rest = Keff.add(Y_rest, (self.s1 % Keff.M, 0))
        X_sc = Keff.add(X_sc, Keff.scale(p2v % Keff.M, X_rest))
        Y_sc = Keff.add(Y_sc, Keff.scale(p3v % Keff.M, Y_rest))

        u2 = pow(self.u_iso, 2, Keff.M)
        u3 = pow(self.u_iso, 3, Keff.M)
        x_sc = Keff.add(Keff.scale(u2, X_sc), ((p2v * self.r_iso) % Keff.M, 0))
        y_sc = Keff.add(
            Keff.add(Keff.scale(u3, Y_sc), Keff.scale((self.s_iso * u2 * pv) % Keff.M, X_sc)),
            ((p3v * self.t_iso) % Keff.M, 0),
        )

        # Verify scaled Weierstrass equation mod p^eff
        a1, a2, a3, a4, a6 = self.weier
        lhs = Keff.add(
            Keff.add(Keff.mul(y_sc, y_sc), Keff.scale((a1 * pv) % Keff.M, Keff.mul(x_sc, y_sc))),
            Keff.scale((a3 * p3v) % Keff.M, y_sc),
        )
        x2 = Keff.mul(x_sc, x_sc)
        x3 = Keff.mul(x2, x_sc)
        rhs = Keff.add(
            Keff.add(
                Keff.add(x3, Keff.scale((a2 * p2v) % Keff.M, x2)),
                Keff.scale((a4 * p2v * p2v) % Keff.M, x_sc),
            ),
            ((a6 * p3v * p3v) % Keff.M, 0),
        )
        assert lhs == rhs
        return 2 * v, x_sc, 3 * v, y_sc, eff


# ==============================================================================
# 2. Paper 07 Manin Tables, Gamma_0(22) -> Gamma_0(11) Descent, and Farey Symbols
# ==============================================================================

def build_paper07_manin_tables() -> tuple[Any, Any, list[int], list[int]]:
    """Build exact primitive Manin symbols u14 on P^1(Z/14Z) and u11 on P^1(Z/11Z)
    directly from Paper 07's X_1(7) and genus-1 X_1(11) Sczech 1-cocycles."""
    VS7, _ = mt.reconstruct_X1_7()
    S11, _ = mt.reconstruct_X1_11_proj()
    S7_c1 = {k: v[1] for k, v in VS7.items()}

    pts14, idx14, key14, _, _, _ = mt.build_gamma0_schreier(14)
    u14_arr = [-sum(S7_c1[(c % 2, d % 2, (k * c) % 7, (k * d) % 7)] for k in range(1, 7)) // 56 for (c, d) in pts14]

    def u14(c: int, d: int) -> int:
        return u14_arr[idx14[key14(c, d)]]

    pts22, idx22, key22, _, _, _ = mt.build_gamma0_schreier(22)
    u22_arr = [-sum(S11[(c % 2, d % 2, (k * c) % 11, (k * d) % 11)] for k in range(1, 11)) // 88 for (c, d) in pts22]

    pts11, idx11, key11, _, _, _ = mt.build_gamma0_schreier(11)
    u11_raw = []
    for (c, d) in pts11:
        k11 = key11(c, d)
        lifts = [i for i, (c2, d2) in enumerate(pts22) if key11(c2, d2) == k11]
        assert len(lifts) == 3
        u11_raw.append(sum(u22_arr[i] for i in lifts))
    if math.gcd(*u11_raw) != 1:
        raise ArithmeticError("The level-22 trace must already be primitive")
    u11_arr = u11_raw
    assert all(u11_arr[i] + u11_arr[idx11[key11(d, -c)]] == 0 for i, (c, d) in enumerate(pts11))
    assert all(u11_arr[i] + u11_arr[idx11[key11(d, -c + d)]] + u11_arr[idx11[key11(-c + d, -c)]] == 0 for i, (c, d) in enumerate(pts11))
    assert all(u11_arr[i] + u11_arr[idx11[key11(-c, d)]] == 0 for i, (c, d) in enumerate(pts11))

    def u11(c: int, d: int) -> int:
        return u11_arr[idx11[key11(c, d)]]

    return u14, u11, u14_arr, u11_arr


def build_farey_symbol(M_lvl: int) -> tuple[list[tuple[int, int]], list[tuple[int, int, tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int], tuple[tuple[int, int], tuple[int, int]]]]]:
    """Kulkarni Farey symbol for torsion-free Gamma_0(M_lvl) (M_lvl in {11, 14})."""
    fracs = [(0, 1), (1, 1)]
    S = ((0, -1), (1, 0))

    def edge_mat(p0: tuple[int, int], p1: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
        return ((p1[0], p0[0]), (p1[1], p0[1]))

    def find_pairings(fr: list[tuple[int, int]]) -> dict[int, tuple[int, tuple[tuple[int, int], tuple[int, int]]]]:
        k = len(fr) - 1
        mats = [edge_mat(fr[i], fr[i + 1]) for i in range(k)]
        paired: dict[int, tuple[int, tuple[tuple[int, int], tuple[int, int]]]] = {}
        for i in range(k):
            if i in paired:
                continue
            for j in range(i + 1, k):
                if j in paired:
                    continue
                g = mt.mat_mul_2(mt.mat_mul_2(mats[j], S), mt.mat_inv_2(mats[i]))
                if g[1][0] % M_lvl == 0:
                    if g[0][0] < 0:
                        g = ((-g[0][0], -g[0][1]), (-g[1][0], -g[1][1]))
                    paired[i] = (j, g)
                    paired[j] = (i, mt.mat_inv_2(g))
                    break
        return paired

    while True:
        paired = find_pairings(fracs)
        unpaired = [i for i in range(len(fracs) - 1) if i not in paired]
        if not unpaired:
            break
        i_split = min(unpaired, key=lambda i: fracs[i][1] + fracs[i + 1][1])
        med = (fracs[i_split][0] + fracs[i_split + 1][0], fracs[i_split][1] + fracs[i_split + 1][1])
        fracs.insert(i_split + 1, med)

    pairs = []
    seen = set()
    for i in range(len(fracs) - 1):
        if i in seen:
            continue
        j, g = paired[i]
        seen.add(i)
        seen.add(j)
        pairs.append((i, j, fracs[i], fracs[i + 1], fracs[j], fracs[j + 1], g))
    return fracs, pairs


def get_traceless_Wp(M_lvl: int, p: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Return traceless Atkin-Lehner involution W_p with W_p^2 = -p*I and W_p(Z_p) = P^1(Q_p) \\ Z_p."""
    N0 = M_lvl // p
    if N0 == 1:
        return ((0, -1), (p, 0))
    for x in range(1, N0 + 1):
        if (1 + p * x * x) % N0 == 0:
            y = -(1 + p * x * x) // N0
            W = ((p * x, y), (M_lvl, -p * x))
            assert mt.mat_mul_2(W, W) == ((-p, 0), (0, -p))
            return W
    raise ValueError(f"No traceless involution W_{p} for level {M_lvl}")


def apply_mat_cusp(A: tuple[tuple[int, int], tuple[int, int]], r: tuple[int, int]) -> tuple[int, int]:
    n = A[0][0] * r[0] + A[0][1] * r[1]
    d = A[1][0] * r[0] + A[1][1] * r[1]
    if d == 0:
        return (1, 0)
    if d < 0:
        n, d = -n, -d
    g = math.gcd(abs(n), d)
    return (n // g, d // g)


# ==============================================================================
# 3. Pollack-Stevens Overconvergent Lifting Engine & Harmonic P^1(Q_p) Measure
# ==============================================================================

class OverconvergentSczechSymbol:
    """Pollack-Stevens overconvergent distribution lift of Paper 07's elliptic-unit Sczech cocycle."""

    def __init__(self, M_lvl: int, p: int, a_p: int, u_fn: Any, prec: int = 16):
        self.M_lvl = M_lvl
        self.p = p
        self.a_p = a_p
        self.u_fn = u_fn
        self.prec = prec
        # Lift in Pollack-Stevens filtration Fil^{M_filt} with buffer M_filt = prec + 3 so that
        # log_p-series denominators j (v_p(j) <= 2 for j < 30, p >= 7) never erode precision below p^prec.
        self.M_filt = prec + 3
        self.K = self.M_filt + 2
        self.S = sum(padic_val(j, p) for j in range(1, self.K + 1)) + 4
        self.scale = p**self.S
        self.W = self.M_filt + self.S + 4
        self.mod = p ** (self.W + self.S)

        self.fracs, self.pairs = build_farey_symbol(M_lvl)
        self.R = len(self.pairs)
        self.binom = [[0] * (self.K + 1) for _ in range(self.K + 1)]
        for n in range(self.K + 1):
            self.binom[n][0] = 1
            for k in range(1, n + 1):
                self.binom[n][k] = self.binom[n - 1][k - 1] + self.binom[n - 1][k]

        self.Wp = get_traceless_Wp(M_lvl, p)
        self.w_p = -a_p
        self.mus: list[list[int]] = []
        self.iterations: int = 0
        self.min_moment_val: int = 0
        self._init_coset_table()

    def _dist_zero(self) -> list[int]:
        return [0] * self.K

    def _dist_add(self, A: list[int], B: list[int]) -> list[int]:
        mod = self.mod
        return [(a + b) % mod for a, b in zip(A, B)]

    def _dist_sub(self, A: list[int], B: list[int]) -> list[int]:
        mod = self.mod
        return [(a - b) % mod for a, b in zip(A, B)]

    def _dist_neg(self, A: list[int]) -> list[int]:
        mod = self.mod
        return [(-a) % mod for a in A]

    def _act_matrix(self, mu: list[int], gamma: tuple[tuple[int, int], tuple[int, int]]) -> list[int]:
        a, b = gamma[0]
        c, d = gamma[1]
        mod = self.mod
        K = self.K
        assert a % self.p != 0 and c % self.p == 0
        inva = pow(a, -1, mod)
        r = (-c * inva) % mod
        ba = (b * inva) % mod
        da = (d * inva) % mod
        s = [0] * K
        s[0] = ba
        coeff1 = (da + ba * r) % mod
        rp = 1
        for m in range(1, K):
            s[m] = (coeff1 * rp) % mod
            rp = (rp * r) % mod
            if rp == 0:
                break
        out = [0] * K
        out[0] = mu[0] % mod
        cur = s[:]
        for j in range(1, K):
            val = 0
            for i in range(K):
                if cur[i]:
                    val += cur[i] * mu[i]
            out[j] = val % mod
            if j + 1 < K:
                nxt = [0] * K
                for i in range(K):
                    ci = cur[i]
                    if ci == 0:
                        continue
                    for m in range(K - i):
                        sm = s[m]
                        if sm:
                            nxt[i + m] += ci * sm
                cur = [x % mod for x in nxt]
        return out

    def _solve_T_minus_1(self, nu: list[int]) -> list[int]:
        p = self.p
        mod = self.mod
        K = self.K
        assert nu[0] % (p**self.prec) == 0
        mu = [0] * K
        for j in range(1, K):
            rhs = nu[j]
            for i in range(j - 1):
                rhs -= self.binom[j][i] * mu[i]
            rhs %= mod
            vj = padic_val(j, p)
            if vj > 0:
                pj = p**vj
                assert rhs % pj == 0
                mu[j - 1] = ((rhs // pj) * pow(j // pj, -1, mod)) % mod
            else:
                mu[j - 1] = (rhs * pow(j, -1, mod)) % mod
        mu[K - 1] = 0
        return mu

    def _init_coset_table(self) -> None:
        self.base_mu = [0] * (self.R + 1)
        self.base_mu[0] = -self.u_fn(0, 1)
        for r, (_, _, p0, p1, q0, q1, g) in enumerate(self.pairs):
            v_i = self.u_fn(p1[1], p0[1])
            v_j = self.u_fn(q1[1], q0[1])
            assert v_i + v_j == 0
            self.base_mu[r + 1] = v_i

        pts, idx, key, reps_dict, _, _ = mt.build_gamma0_schreier(self.M_lvl)
        reps = [reps_dict[pk] for pk in pts]
        self.pts, self.idx, self.key, self.reps = pts, idx, key, reps
        n_cos = len(pts)

        def coset_of(M: tuple[tuple[int, int], tuple[int, int]]) -> tuple[int, tuple[tuple[int, int], tuple[int, int]]]:
            c = idx[key(M[1][0], M[1][1])]
            gamma = mt.mat_mul_2(M, mt.mat_inv_2(reps[c]))
            assert gamma[1][0] % self.M_lvl == 0
            return c, gamma

        def right_mul(expr: list, mat: tuple[tuple[int, int], tuple[int, int]]) -> list:
            return [(sgn, b_idx, mt.mat_mul_2(rg, mat)) for (sgn, b_idx, rg) in expr]

        def neg_expr(expr: list) -> list:
            return [(-sgn, b_idx, rg) for (sgn, b_idx, rg) in expr]

        known: dict[int, list] = {}

        def reg(M: tuple[tuple[int, int], tuple[int, int]], expr: list) -> bool:
            c, gamma = coset_of(M)
            if c not in known:
                known[c] = right_mul(expr, gamma)
                return True
            return False

        reg(((1, 0), (0, 1)), [(-1, 0, ((1, 0), (0, 1)))])
        for r, (_, _, p0, p1, q0, q1, g) in enumerate(self.pairs):
            reg(((p1[0], p0[0]), (p1[1], p0[1])), [(1, r + 1, ((1, 0), (0, 1)))])
            reg(((q1[0], q0[0]), (q1[1], q0[1])), [(-1, r + 1, mt.mat_inv_2(g))])

        S = ((0, -1), (1, 0))
        U = ((0, -1), (1, 1))  # U = S * T (matching manuscript and Lean convention)
        U2 = mt.mat_mul_2(U, U)
        changed = True
        while changed and len(known) < n_cos:
            changed = False
            for c in list(known.keys()):
                if reg(mt.mat_mul_2(reps[c], S), neg_expr(known[c])):
                    changed = True
            for c in range(n_cos):
                M0 = reps[c]
                M1 = mt.mat_mul_2(M0, U)
                M2 = mt.mat_mul_2(M0, U2)
                c0, g0 = coset_of(M0)
                c1, g1 = coset_of(M1)
                c2, g2 = coset_of(M2)
                in_k = [c0 in known, c1 in known, c2 in known]
                if sum(in_k) == 2:
                    if not in_k[0]:
                        if reg(M0, neg_expr(right_mul(known[c1], mt.mat_inv_2(g1)) + right_mul(known[c2], mt.mat_inv_2(g2)))):
                            changed = True
                    elif not in_k[1]:
                        if reg(M1, neg_expr(right_mul(known[c0], mt.mat_inv_2(g0)) + right_mul(known[c2], mt.mat_inv_2(g2)))):
                            changed = True
                    elif not in_k[2]:
                        if reg(M2, neg_expr(right_mul(known[c0], mt.mat_inv_2(g0)) + right_mul(known[c1], mt.mat_inv_2(g1)))):
                            changed = True
        assert len(known) == n_cos
        self.coset_expr = known

    def path_inf_to(self, a: int, b: int) -> list[tuple[int, int, tuple[tuple[int, int], tuple[int, int]]]]:
        if b == 0:
            return []
        if b < 0:
            a, b = -a, -b
        g0 = math.gcd(abs(a), b)
        a //= g0
        b //= g0
        p_m2, p_m1 = 0, 1
        q_m2, q_m1 = 1, 0
        num, den = a, b
        k = 0
        out = []
        while den != 0:
            qv = num // den
            num, den = den, num - qv * den
            pk = qv * p_m1 + p_m2
            qk = qv * q_m1 + q_m2
            if k & 1:
                M = ((pk, p_m1), (qk, q_m1))
                path_sgn = 1
            else:
                M = ((p_m1, pk), (q_m1, qk))
                path_sgn = -1
            c = self.idx[self.key(M[1][0], M[1][1])]
            gamma = mt.mat_mul_2(M, mt.mat_inv_2(self.reps[c]))
            ginv = mt.mat_inv_2(gamma)
            for (es, eb, eg) in self.coset_expr[c]:
                out.append((path_sgn * es, eb, mt.mat_mul_2(eg, ginv)))
            p_m2, p_m1 = p_m1, pk
            q_m2, q_m1 = q_m1, qk
            k += 1
        return out

    def eval_path_inf_to(self, a: int, b: int) -> list[int]:
        acc = self._dist_zero()
        for (sgn, b_idx, rg) in self.path_inf_to(a, b):
            term = self._act_matrix(self.mus[b_idx], rg)
            acc = self._dist_add(acc, term) if sgn == 1 else self._dist_sub(acc, term)
        return acc

    def eval_divisor(self, r1: tuple[int, int], r2: tuple[int, int]) -> list[int]:
        return self._dist_sub(self.eval_path_inf_to(r2[0], r2[1]), self.eval_path_inf_to(r1[0], r1[1]))

    def lift(self) -> list[list[int]]:
        p = self.p
        mod = self.mod
        sc = self.scale

        def compute_rhs_T(mus_edges: list[list[int]]) -> list[int]:
            T_mat = ((1, 1), (0, 1))
            rhs = self._dist_zero()
            for r, (_, _, _, _, _, _, g) in enumerate(self.pairs):
                diff = self._dist_sub(mus_edges[r], self._act_matrix(mus_edges[r], mt.mat_inv_2(g)))
                rhs = self._dist_add(rhs, diff)
            return self._dist_neg(self._act_matrix(rhs, T_mat))

        mus_edges = [[(self.base_mu[r + 1] * sc) % mod] + [0] * (self.K - 1) for r in range(self.R)]
        rhs0 = compute_rhs_T(mus_edges)
        defect = (self.base_mu[0] * sc - rhs0[1]) % mod
        if defect != 0:
            fixed = False
            for r in range(self.R):
                probe = [self._dist_zero() for _ in range(self.R)]
                probe[r][1] = 1
                resp = compute_rhs_T(probe)[1] % mod
                if resp % p != 0:
                    mus_edges[r][1] = (defect * pow(resp, -1, mod)) % mod
                    fixed = True
                    break
            assert fixed
        rhs_chk = compute_rhs_T(mus_edges)
        mu0 = self._solve_T_minus_1(rhs_chk)
        mus = [mu0] + mus_edges

        up_table = []
        for r, (_, _, p0, p1, _, _, _) in enumerate(self.pairs):
            terms_r = []
            for a in range(p):
                ga = ((1, a), (0, p))
                for (sgn, b_idx, rg) in self.path_inf_to(p1[0] + a * p1[1], p * p1[1]):
                    terms_r.append((sgn, b_idx, mt.mat_mul_2(rg, ga)))
                for (sgn, b_idx, rg) in self.path_inf_to(p0[0] + a * p0[1], p * p0[1]):
                    terms_r.append((-sgn, b_idx, mt.mat_mul_2(rg, ga)))
            assert sum(sgn * self.base_mu[b_idx] for (sgn, b_idx, _) in terms_r) == self.a_p * self.base_mu[r + 1]
            up_table.append(terms_r)

        check_mod = (p**self.M_filt) * sc
        converged = False
        for it in range(1, self.M_filt + 15):
            new_edges = []
            for r in range(self.R):
                acc = self._dist_zero()
                for (sgn, b_idx, mat) in up_table[r]:
                    t_dist = self._act_matrix(mus[b_idx], mat)
                    acc = self._dist_add(acc, t_dist) if sgn == 1 else self._dist_sub(acc, t_dist)
                if self.a_p == -1:
                    acc = self._dist_neg(acc)
                new_edges.append(acc)
            for r in range(self.R):
                assert (new_edges[r][0] - self.base_mu[r + 1] * sc) % check_mod == 0
            rhs_new = compute_rhs_T(new_edges)
            assert (rhs_new[1] - self.base_mu[0] * sc) % check_mod == 0
            new_mus = [self._solve_T_minus_1(rhs_new)] + new_edges
            # Pollack-Stevens Fil^{M_filt} convergence: moment j converges modulo p^(M_filt - j)
            if all(
                (new_mus[b][j] - mus[b][j]) % ((p ** (self.M_filt - j)) * sc) == 0
                for b in range(self.R + 1)
                for j in range(self.M_filt)
            ):
                mus = new_mus
                self.iterations = it
                converged = True
                break
            mus = new_mus
        if not converged:
            raise RuntimeError(f"Overconvergent U_{p} lift failed to converge in Fil^{self.M_filt} within {self.M_filt + 14} iterations")

        # Verify exact Z_p-integrality (divisibility by sc) in Fil^{M_filt} for every 0 <= j < M_filt
        self.min_moment_val = min(
            padic_val(mus[b][j] % ((p ** (self.M_filt - j)) * sc), p) - self.S
            for b in range(self.R + 1)
            for j in range(self.M_filt)
        )
        assert self.min_moment_val >= 0
        self.mus = []
        for d in mus:
            row_m = [0] * self.K
            for j in range(self.M_filt):
                filt_m = p ** (self.M_filt - j)
                rem = d[j] % (filt_m * sc)
                assert rem % sc == 0, f"Non-integral moment at j={j}: rem={rem}"
                row_m[j] = (rem // sc) % filt_m
            self.mus.append(row_m)
        self.mod = p**self.M_filt
        return self.mus

    def check_harmonic_invariance(self, test_mat: tuple[tuple[int, int], tuple[int, int]]) -> bool:
        """Spot-check Gamma_0(N_0) Cauchy-integral invariance on D = {1/3} - {0}, tau = 1 + sqrt(D_test) mod p^prec."""
        p = self.p
        D_test = next(d for d in [2, 3, 5, 7, 11] if mt.kronecker_symbol(d, p) == -1)
        Kq = QpQuad(p, D_test, self.prec)
        tau = (1, 1)

        def eval_cauchy(r1: tuple[int, int], r2: tuple[int, int], tau_pt: tuple[int, int]) -> tuple[int, int]:
            tot = (0, 0)
            for a in range(p):
                ga = ((1, a), (0, p))
                mu_a = self.eval_divisor(apply_mat_cusp(ga, r1), apply_mat_cusp(ga, r2))
                if self.a_p == -1:
                    mu_a = self._dist_neg(mu_a)
                inv_apt = Kq.inv(Kq.add((a % Kq.M, 0), tau_pt))
                cur = Kq.neg(inv_apt)
                step = Kq.scale((-p) % Kq.M, inv_apt)
                for j in range(self.K):
                    tot = Kq.add(tot, Kq.scale(mu_a[j] % Kq.M, cur))
                    cur = Kq.mul(cur, step)
            mu_W = self.eval_divisor(apply_mat_cusp(self.Wp, r1), apply_mat_cusp(self.Wp, r2))
            W00, W01 = self.Wp[0]
            W10, W11 = self.Wp[1]
            num0 = (W11 % Kq.M, 0)
            num1 = ((-W10) % Kq.M, 0)
            den0 = Kq.sub((W01 % Kq.M, 0), Kq.scale(W11 % Kq.M, tau_pt))
            den1 = Kq.sub(Kq.scale(W10 % Kq.M, tau_pt), (W00 % Kq.M, 0))
            inv_d0 = Kq.inv(den0)
            ratio = Kq.neg(Kq.mul(den1, inv_d0))
            c0 = Kq.mul(num0, inv_d0)
            c1 = Kq.add(Kq.mul(num1, inv_d0), Kq.mul(c0, ratio))
            part2 = Kq.scale(mu_W[0] % Kq.M, c0)
            cur = c1
            for j in range(1, self.K):
                part2 = Kq.add(part2, Kq.scale(mu_W[j] % Kq.M, cur))
                cur = Kq.mul(cur, ratio)
            return Kq.add(tot, Kq.scale((-self.w_p) % Kq.M, part2))

        r1, r2 = (0, 1), (1, 3)
        a, b = test_mat[0]
        c, d = test_mat[1]
        num_gi = Kq.sub(Kq.scale(d % Kq.M, tau), (b % Kq.M, 0))
        den_gi = Kq.sub((a % Kq.M, 0), Kq.scale(c % Kq.M, tau))
        tau_gi = Kq.mul(num_gi, Kq.inv(den_gi))
        fac = Kq.inv(Kq.mul(den_gi, den_gi))
        lhs = eval_cauchy(apply_mat_cusp(test_mat, r1), apply_mat_cusp(test_mat, r2), tau)
        rhs = Kq.mul(fac, eval_cauchy(r1, r2, tau_gi))
        return lhs == rhs

    def padic_L_derivatives(self, cond: int, chi_vals: list[int]) -> tuple[int, int, int, int]:
        """Compute (Birch-Stevens, L_p(1), L'_p(1), L''_p(1)) mod p^prec for odd character chi mod `cond`."""
        p = self.p
        mod = self.mod
        K = self.K
        log_cond = padic_log_unit(cond, p, self.W)
        bs_alg = 0
        L0 = L1 = L2 = 0
        for a in range(1, cond):
            ca = chi_vals[a]
            if ca == 0:
                continue
            bs_alg += ca * self.eval_path_inf_to(a, cond)[0]
            for b in range(p):
                num_ab = a + b * cond
                if num_ab % p == 0:
                    continue
                mu_raw = self.eval_path_inf_to(num_ab, p * cond)
                if self.a_p == -1:
                    mu_raw = self._dist_neg(mu_raw)
                L0 = (L0 + ca * mu_raw[0]) % mod
                l_ser = [0] * K
                l_ser[0] = (padic_log_unit(num_ab, p, self.W) - log_cond) % mod
                pc_n = (p * cond * pow(num_ab, -1, mod)) % mod
                cur = pc_n
                for j in range(1, K):
                    vj = padic_val(j, p)
                    pj = p**vj
                    c_j = ((cur // pj) * pow(j // pj, -1, mod)) % mod
                    l_ser[j] = c_j if (j & 1) else (-c_j) % mod
                    cur = (cur * pc_n) % mod
                L1 = (L1 + ca * sum(l_ser[j] * mu_raw[j] for j in range(K))) % mod
                l2_ser = [0] * K
                for i in range(K):
                    li = l_ser[i]
                    if li == 0:
                        continue
                    for j in range(K - i):
                        l2_ser[i + j] = (l2_ser[i + j] + li * l_ser[j]) % mod
                L2 = (L2 + ca * sum(l2_ser[j] * mu_raw[j] for j in range(K))) % mod
        cm = p**self.prec
        return bs_alg % cm, L0 % cm, L1 % cm, L2 % cm

    def darmon_multiplicative_integral(
        self,
        Kq: QpQuad,
        r1: tuple[int, int],
        r2: tuple[int, int],
        tau: tuple[int, int],
    ) -> tuple[int, int]:
        """Evaluate J_ratio(tau; r1 -> r2) = f_{P^1(Q_p)} ((t-tau)/(t-tau_bar)) dmu_{r1->r2}(t) in O_{K_p}^x."""
        p = self.p
        K = self.K
        if Kq.p != p or Kq.prec > self.prec or self.K > p*p:
            raise ValueError("Incompatible precision for this integral")
        # Work one digit higher for division by j. The final result is
        # independent of the extra digit chosen for tau since v_p(j) <= 1
        # and both log arguments have nonconstant term divisible by p.
        modulus = Kq.M
        Kq = QpQuad(p, Kq.D, Kq.prec + 1)
        w_sign = -self.w_p
        tau_bar = Kq.conj(tau)
        prod_unit = (1, 0)
        log_sum = (0, 0)
        for a in range(p):
            ga = ((1, a), (0, p))
            mu_a = self.eval_divisor(apply_mat_cusp(ga, r1), apply_mat_cusp(ga, r2))
            if self.a_p == -1:
                mu_a = self._dist_neg(mu_a)
            # Root-of-unity exponents require actual integer masses.
            m0 = self.a_p * classical_symbol(self, apply_mat_cusp(ga, r1), apply_mat_cusp(ga, r2))
            assert (m0 - mu_a[0]) % self.mod == 0
            ap_t = Kq.add((a % Kq.M, 0), tau)
            ap_tb = Kq.add((a % Kq.M, 0), tau_bar)
            prod_unit = Kq.mul(prod_unit, Kq.pow(Kq.mul(ap_t, Kq.inv(ap_tb)), m0))
            step1 = Kq.scale(p, Kq.inv(ap_t))
            step2 = Kq.scale(p, Kq.inv(ap_tb))
            cur1, cur2 = step1, step2
            for j in range(1, K):
                diff = Kq.sub(cur1, cur2)
                vj = padic_val(j, p)
                if vj > 0:
                    diff = Kq.div_p(diff, vj)
                inv_ju = pow(j // (p**vj), -1, Kq.M)
                coeff = Kq.scale(inv_ju if (j & 1) else (-inv_ju) % Kq.M, diff)
                log_sum = Kq.add(log_sum, Kq.scale(mu_a[j] % Kq.M, coeff))
                cur1 = Kq.mul(cur1, step1)
                cur2 = Kq.mul(cur2, step2)

        mu_W = self.eval_divisor(apply_mat_cusp(self.Wp, r1), apply_mat_cusp(self.Wp, r2))
        mW0 = classical_symbol(self, apply_mat_cusp(self.Wp, r1), apply_mat_cusp(self.Wp, r2))
        assert (mW0 - mu_W[0]) % self.mod == 0
        W00, W01 = self.Wp[0]
        W10, W11 = self.Wp[1]
        A0 = Kq.sub((W01 % Kq.M, 0), Kq.scale(W11 % Kq.M, tau))
        A0b = Kq.conj(A0)
        prod_unit = Kq.mul(prod_unit, Kq.pow(Kq.mul(A0, Kq.inv(A0b)), w_sign * mW0))
        r1_w = Kq.mul(Kq.sub(Kq.scale(W10 % Kq.M, tau), (W00 % Kq.M, 0)), Kq.inv(A0))
        r1_wb = Kq.conj(r1_w)
        cur1, cur2 = r1_w, r1_wb
        for j in range(1, K):
            diff = Kq.sub(cur1, cur2)
            vj = padic_val(j, p)
            if vj > 0:
                diff = Kq.div_p(diff, vj)
            inv_ju = pow(j // (p**vj), -1, Kq.M)
            sgn = (1 if (j & 1) else -1) * w_sign
            coeff = Kq.scale((sgn * inv_ju) % Kq.M, diff)
            log_sum = Kq.add(log_sum, Kq.scale(mu_W[j] % Kq.M, coeff))
            cur1 = Kq.mul(cur1, r1_w)
            cur2 = Kq.mul(cur2, r1_wb)
        x, y = Kq.mul(prod_unit, Kq.exp_p(log_sum))
        return x % modulus, y % modulus


# ==============================================================================
# 4. Narrow Class Forms, Exact Algebraic Certification & Two-Prime Infinite Order
# ==============================================================================

def fundamental_pell_unit(D: int) -> tuple[int, int]:
    """Exact fundamental positive solution (T, U) to T^2 - D*U^2 = 4 (totally positive unit in O_D).

    Uses exact continued fractions with no arbitrary search cutoff:
      - If D = 4*d0 (even fundamental discriminant), T^2 - D*U^2 = 4 <=> (T/2)^2 - d0*U^2 = 1,
        solved directly by the continued fraction of sqrt(d0), returning (2*t0, u0).
      - If D == 1 (mod 4), solved directly by the continued fraction of (1 + sqrt(D))/2:
        period-end convergents p_k/q_k attain the Pell norm (2*p_k - q_k)^2 - D*q_k^2 = +-4,
        and the first convergent attaining +4 yields the exact fundamental totally positive unit (T, U).
    """
    sq = math.isqrt(D)
    assert sq * sq != D and D > 0 and (D % 4 in (0, 1))
    if D % 4 == 0:
        d0 = D // 4
        a0 = math.isqrt(d0)
        assert a0 * a0 != d0
        m, d, a = 0, 1, a0
        p_prev, p_curr = 1, a0
        q_prev, q_curr = 0, 1
        while p_curr * p_curr - d0 * q_curr * q_curr != 1:
            m = d * a - m
            d = (d0 - m * m) // d
            a = (a0 + m) // d
            p_prev, p_curr = p_curr, a * p_curr + p_prev
            q_prev, q_curr = q_curr, a * q_curr + q_prev
        return 2 * p_curr, q_curr
    P, Q = 1, 2
    a = (P + sq) // Q
    p_prev, p_curr = 1, a
    q_prev, q_curr = 0, 1
    while True:
        T = 2 * p_curr - q_curr
        U = q_curr
        if T * T - D * U * U == 4:
            return T, U
        P = a * Q - P
        Q = (D - P * P) // Q
        a = (P + sq) // Q
        p_prev, p_curr = p_curr, a * p_curr + p_prev
        q_prev, q_curr = q_curr, a * q_curr + q_prev


def narrow_class_forms(D: int, p: int, N0: int) -> list[tuple[tuple[int, int, int], tuple[tuple[int, int], tuple[int, int]], tuple[int, int, int], int]]:
    """Enumerate all SL_2(Z)-reduced primitive narrow classes of disc D > 0, their exact narrow
    inverse-class indices (via the reduced inverse representative (C, B, A) of [A, B, C]^{-1}),
    and conjugate each class into a Gamma_0(N0)-admissible form."""
    sq = math.isqrt(D)
    reduced: list[tuple[int, int, int]] = []
    form_to_class: dict[tuple[int, int, int], int] = {}
    for B in range(1, sq + 1):
        if (D - B * B) % 4 != 0:
            continue
        rem = (D - B * B) // 4
        for A_abs in range(1, sq + 1):
            if rem % A_abs != 0 or not (sq - B < 2 * A_abs <= sq + B):
                continue
            for sgn in (1, -1):
                A = sgn * A_abs
                C = -rem // A
                if math.gcd(math.gcd(abs(A), abs(B)), abs(C)) != 1 or (A, B, C) in form_to_class:
                    continue
                cls_idx = len(reduced)
                cur = (A, B, C)
                while cur not in form_to_class:
                    form_to_class[cur] = cls_idx
                    a0, b0, c0 = cur
                    s_mag = (sq + b0) // (2 * abs(c0))
                    s = s_mag if c0 > 0 else -s_mag
                    cur = (c0, -b0 + 2 * c0 * s, a0 - b0 * s + c0 * s * s)
                reduced.append((A, B, C))

    T, U = fundamental_pell_unit(D)
    out = []
    for (A, B, C) in reduced:
        # Narrow inverse of [A, B, C] is [A, -B, C] ~_SL2(Z) [C, B, A] (via S = (0,-1; 1,0)), already reduced!
        inv_cls_idx = form_to_class[(C, B, A)]
        found = None
        for m in range(0, 20):
            for n in range(-10, 11):
                if math.gcd(m, abs(n)) != 1:
                    continue
                Ap = A * m * m + B * m * n + C * n * n
                if Ap == 0 or Ap % N0 != 0 or Ap % p == 0:
                    continue
                if m == 0:
                    r, s = -n, 0
                elif n == 0:
                    r, s = 0, m
                else:
                    s = pow(m, -1, abs(n))
                    r = (m * s - 1) // n
                assert m * s - n * r == 1
                Bp = 2 * A * m * r + B * (m * s + n * r) + 2 * C * n * s
                Cp = A * r * r + B * r * s + C * s * s
                k_sh = round(Fraction(-Bp, 2 * Ap))
                Bp2 = Bp + 2 * Ap * k_sh
                Cp2 = Ap * k_sh * k_sh + Bp * k_sh + Cp
                gamma = (((T - Bp2 * U) // 2, -Cp2 * U), (Ap * U, (T + Bp2 * U) // 2))
                assert gamma[0][0] * gamma[1][1] - gamma[0][1] * gamma[1][0] == 1 and gamma[1][0] % N0 == 0
                found = ((Ap, Bp2, Cp2), gamma, (A, B, C), inv_cls_idx)
                break
            if found:
                break
        assert found is not None
        out.append(found)
    return out


# Algebraic candidates compared with local definite ratios.
# Format: (curve, D, form_ABC, f_coeffs_desc, galois_type, notes)
CERTIFIED_STARK_HEEGNER_CATALOG: list[dict[str, Any]] = [
    # --- E_14a1 (p = 7, Gamma_0(14), direct from Paper 07 X_1(7) Sczech cocycle) ---
    {"curve": "E_14a1", "p": 7, "N0": 2, "D": 33,  "form": (2, -1, -4),    "f": [11, -7],                   "galois": "Genus (Q(sqrt(-11)))"},
    {"curve": "E_14a1", "p": 7, "N0": 2, "D": 321, "form": (2, -1, -40),   "f": [107, -51, -156, 101],      "galois": "D_12 (non-abelian cubic)"},
    {"curve": "E_14a1", "p": 7, "N0": 2, "D": 377, "form": (-1142, 225, -11), "f": [13, 55, 13],            "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_14a1", "p": 7, "N0": 2, "D": 465, "form": (-1140, 225, -11), "f": [845, -721],             "galois": "Genus (Q(sqrt(-155)))"},
    {"curve": "E_14a1", "p": 7, "N0": 2, "D": 545, "form": (-1340, 265, -13), "f": [45, -73, 29],           "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_14a1", "p": 7, "N0": 2, "D": 745, "form": (-1538, 305, -15), "f": [20480, 832, -7151],     "galois": "D_8 (non-abelian quartic)"},
    # --- E_11a1 (p = 11, Gamma_0(11), descended directly from Paper 07 X_1(11) Sczech cocycle) ---
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 205, "form": (-7, -3, 7),    "f": [41, 170, -995],           "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 305, "form": (-10, -5, 7),   "f": [61, -267, 151],           "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 316, "form": (-10, -6, 7),   "f": [4, 45, 86, 2],            "galois": "D_12 (collinear S_3 cubic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 321, "form": (-12, -9, 5),   "f": [3, 13, -58, -47],         "galois": "D_12 (collinear S_3 cubic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 469, "form": (-15, -13, 5),  "f": [268, -259, -2968, -2989], "galois": "D_12 (collinear S_3 cubic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 545, "form": (-13, -5, 10),  "f": [109, 581, 431],           "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 568, "form": (-14, -8, 9),   "f": [71, 10, -35, 4],          "galois": "D_12 (collinear S_3 cubic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 776, "form": (-13, -10, 13), "f": [8, 7, -147],              "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 777, "form": (-14, -7, 13),  "f": [3, 5, -1],                "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 876, "form": (-15, -6, 14),  "f": [1, 2, -2],                "galois": "D_8 (non-abelian quartic)"},
    {"curve": "E_11a1", "p": 11, "N0": 1, "D": 897, "form": (-21, -15, 8),  "f": [1, 7, -5],                "galois": "D_8 (non-abelian quartic)"},
]


def _ec_order_mod_ell(weier: tuple[int, int, int, int, int], P: tuple[int, int], ell: int) -> int:
    a1, a2, a3, a4, a6 = weier

    def add(A: tuple[int, int] | None, B: tuple[int, int] | None) -> tuple[int, int] | None:
        if A is None:
            return B
        if B is None:
            return A
        x1, y1 = A
        x2, y2 = B
        if x1 == x2:
            if (y1 + y2 + a1 * x1 + a3) % ell == 0:
                return None
            num = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) % ell
            den = (2 * y1 + a1 * x1 + a3) % ell
        else:
            num = (y2 - y1) % ell
            den = (x2 - x1) % ell
        lam = (num * pow(den, -1, ell)) % ell
        x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % ell
        y3 = (-(lam + a1) * x3 - (y1 - lam * x1) - a3) % ell
        return (x3, y3)

    cur: tuple[int, int] | None = P
    k = 1
    while cur is not None:
        cur = add(cur, P)
        k += 1
    return k


def find_two_prime_infinite_order_witness(
    weier: tuple[int, int, int, int, int],
    f_desc: list[int],
    bad_primes: set[int],
) -> dict[str, Any]:
    """
    Find two good primes ell_1, ell_2 >= 13 where f(x) = 0 has a root rx in F_ell and
    g(rx) = (2y + a1*rx + a3)^2 is a nonzero square in F_ell, such that the prime-to-{ell_1, ell_2}
    parts of ord_{ell_1}(P) and ord_{ell_2}(P) differ — proving P has INFINITE ORDER!
    (Valid for ALL points of any degree without even needing explicit y-polynomials:
     any prime ideal L | ell of degree 1 over K_x(sqrt(g(x))) embeds P into E(F_ell)!)
    """
    a1, a2, a3, a4, a6 = weier
    lc = f_desc[0]

    def g_eval(rx: int, ell: int) -> int:
        # (2y + a1*x + a3)^2 = 4*x^3 + (a1^2 + 4*a2)*x^2 + (2*a1*a3 + 4*a4)*x + (a3^2 + 4*a6)
        return (4 * rx**3 + (a1 * a1 + 4 * a2) * rx**2 + (2 * a1 * a3 + 4 * a4) * rx + (a3 * a3 + 4 * a6)) % ell

    witnesses: list[tuple[int, int, int, int]] = []
    for ell in range(13, 600):
        if ell in bad_primes or any(ell % d == 0 for d in range(2, math.isqrt(ell) + 1)):
            continue
        if lc % ell == 0:
            continue
        # A simple root rx of f mod ell with g(rx) a nonzero square mod ell lifts via Hensel's lemma
        # to an embedding Q(P) -> Q_ell sending P to +-(alpha_ell, beta_ell) with reduction +-(rx, ry)
        # in E(F_ell) (both +- choices have the exact same order ord_{F_ell}(rx, ry)).
        # By good-reduction injectivity on prime-to-ell torsion, any finite order m of P satisfies
        # m = ell^a * ord_{F_ell}(rx, ry) for some a >= 0.
        deg = len(f_desc) - 1
        for rx in range(ell):
            fv = 0
            for c in f_desc:
                fv = (fv * rx + c) % ell
            if fv != 0:
                continue
            # Require simple root f'(rx) != 0 mod ell so Hensel's lemma gives an unramified Q_ell embedding!
            fp = 0
            for idx, c in enumerate(f_desc[:-1]):
                fp = (fp * rx + (deg - idx) * c) % ell
            if fp == 0:
                continue
            gv = g_eval(rx, ell)
            if gv == 0 or pow(gv, (ell - 1) // 2, ell) != 1:
                continue
            sq = next(z for z in range(ell) if (z * z - gv) % ell == 0)
            ry = ((sq - a1 * rx - a3) * pow(2, -1, ell)) % ell
            assert (ry * ry + a1 * rx * ry + a3 * ry - (rx**3 + a2 * rx * rx + a4 * rx + a6)) % ell == 0
            ord_p = _ec_order_mod_ell(weier, (rx, ry), ell)
            witnesses.append((ell, rx, ry, ord_p))
            break
        # Check if we already have a certifying pair (ell_1, ell_2)
        if len(witnesses) >= 2:
            for i in range(len(witnesses)):
                for j in range(i + 1, len(witnesses)):
                    l1, rx1, ry1, o1 = witnesses[i]
                    l2, rx2, ry2, o2 = witnesses[j]
                    p1, p2 = o1, o2
                    for q in (l1, l2):
                        while p1 % q == 0:
                            p1 //= q
                        while p2 % q == 0:
                            p2 //= q
                    if p1 != p2:
                        return {
                            "ell1": l1, "rx1": rx1, "ry1": ry1, "ord1": o1,
                            "ell2": l2, "rx2": rx2, "ry2": ry2, "ord2": o2,
                            "coprime_part1": p1, "coprime_part2": p2,
                            "infinite_order_proved": True,
                        }
    raise RuntimeError(f"Failed to find two-prime witness for f={f_desc}")


def _poly_disc_and_res(f_desc: list[int], g_desc: list[int]) -> tuple[int, int]:
    """Exact pure-Python discriminant of f (deg 1, 2, or 3) and Sylvester resultant Res(f, g)."""
    deg = len(f_desc) - 1
    if deg == 1:
        disc = 1
    elif deg == 2:
        a, b, c = f_desc
        disc = b * b - 4 * a * c
    elif deg == 3:
        a, b, c, d = f_desc
        disc = b * b * c * c - 4 * a * c**3 - 4 * b**3 * d - 27 * a * a * d * d + 18 * a * b * c * d
    else:
        raise ValueError(f"Unsupported degree {deg}")

    # Exact Sylvester matrix determinant via Fraction Gaussian elimination
    m = len(f_desc) - 1
    n = len(g_desc) - 1
    sz = m + n
    mat = [[Fraction(0) for _ in range(sz)] for _ in range(sz)]
    for i in range(n):
        for j, coef in enumerate(f_desc):
            mat[i][i + j] = Fraction(coef)
    for i in range(m):
        for j, coef in enumerate(g_desc):
            mat[n + i][i + j] = Fraction(coef)
    det = Fraction(1)
    for col in range(sz):
        piv = next((r for r in range(col, sz) if mat[r][col] != 0), None)
        if piv is None:
            return disc, 0
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        pv = mat[col][col]
        det *= pv
        for r in range(col + 1, sz):
            fac = mat[r][col] / pv
            if fac != 0:
                for c in range(col, sz):
                    mat[r][c] -= fac * mat[col][c]
    assert det.denominator == 1
    return disc, int(det.numerator)


def _squarefree_core(r: Fraction) -> int:
    num = abs(r.numerator) * abs(r.denominator)
    sgn = -1 if r < 0 else 1
    sf = 1
    d = 2
    while d * d <= num:
        e = 0
        while num % d == 0:
            num //= d
            e += 1
        if e & 1:
            sf *= d
        d += 1 if d == 2 else 2
    if num > 1:
        sf *= num
    return sgn * sf


def certify_paper08_full(prec_14: int = 18, prec_11: int = 16) -> dict[str, Any]:
    """Run full deterministic certification of Paper 08."""
    if not __debug__:
        raise RuntimeError("The Paper 08 audit requires assertions. Run without -O.")
    from .sczech_cyclotomic import certify_cyclotomic_branches, certify_simple_complex_zeros
    from .stark_recognition import certify_signed_chart, certify_class_symmetries
    from .stark_galois import certify_stark_galois

    u14_fn, u11_fn, u14_arr, u11_arr = build_paper07_manin_tables()

    # 1. Exact overconvergent Pollack-Stevens lifting from Paper 07 Sczech cocycles
    oc14 = OverconvergentSczechSymbol(14, 7, 1, u14_fn, prec=prec_14)
    oc14.lift()
    oc11 = OverconvergentSczechSymbol(11, 11, 1, u11_fn, prec=prec_11)
    oc11.lift()
    fixed_points = [certify_measure_lift(oc) for oc in (oc14, oc11)]

    # 2. Certify Gamma_0(N_0) harmonic invariance on P^1(Q_p) = Z_p |_| W_p(Z_p)
    harm_checks = {
        "E_14a1_Gamma0_2_gen1": oc14.check_harmonic_invariance(((1, 0), (2, 1))),
        "E_14a1_Gamma0_2_gen2": oc14.check_harmonic_invariance(((3, 1), (2, 1))),
        "E_14a1_T": oc14.check_harmonic_invariance(((1, 1), (0, 1))),
        "E_11a1_S": oc11.check_harmonic_invariance(((0, -1), (1, 0))),
        "E_11a1_T": oc11.check_harmonic_invariance(((1, 1), (0, 1))),
        "E_11a1_SL2Z_elem": oc11.check_harmonic_invariance(((2, 1), (1, 1))),
    }
    assert all(harm_checks.values())

    # 3. Exact Tate parameters & Mazur-Tate-Teitelbaum exceptional-zero L-invariants
    tate14 = TateCurve(1, 0, 1, 4, -6, 7, prec_14)
    tate11 = TateCurve(0, -1, 1, -10, -20, 11, prec_11)

    mod7 = 7**prec_14
    L7_target = tate14.L_inv % mod7
    mtt14_rows = []
    for D in [-3, -19, -59]:
        ad = abs(D)
        chi = [mt.kronecker_symbol(D, a) for a in range(ad)]
        bs, l0, l1, l2 = oc14.padic_L_derivatives(ad, chi)
        assert l0 == 0
        ratio = (l1 * pow(bs, -1, mod7)) % mod7
        assert ratio == L7_target
        bs_s = bs if bs < mod7 // 2 else bs - mod7
        mtt14_rows.append({"D": D, "BS": bs_s, "L0": l0, "L1_over_BS_matches_L7": True})
    # Non-exceptional simple zero D = -43 on E_14a1
    bs43, l0_43, l1_43, _ = oc14.padic_L_derivatives(43, [mt.kronecker_symbol(-43, a) for a in range(43)])
    assert bs43 == 0 and l0_43 == 0 and l1_43 != 0

    mod11 = 11**prec_11
    L11_target = tate11.L_inv % mod11
    bs_re, l0_re, l1_re, _ = oc11.padic_L_derivatives(5, [0, 1, 0, 0, -1])
    bs_im, l0_im, l1_im, _ = oc11.padic_L_derivatives(5, [0, 0, 1, -1, 0])
    assert l0_re == 0 and l0_im == 0
    norm_bs = (bs_re * bs_re + bs_im * bs_im) % mod11
    inv_n = pow(norm_bs, -1, mod11)
    r_re = ((l1_re * bs_re + l1_im * bs_im) * inv_n) % mod11
    r_im = ((l1_im * bs_re - l1_re * bs_im) * inv_n) % mod11
    assert r_im == 0 and r_re == L11_target

    # Exceptional double zeros D = -7, -8, -19 on E_11a1
    double_zero_rows = []
    for D in [-7, -8, -19]:
        ad = abs(D)
        chi = [mt.kronecker_symbol(D, a) for a in range(ad)]
        bs, l0, l1, l2 = oc11.padic_L_derivatives(ad, chi)
        assert bs == 0 and l0 == 0 and l1 == 0 and padic_val(l2, 11) == 2
        double_zero_rows.append({"D": D, "BS": 0, "L0": 0, "L1": 0, "v11_L2": padic_val(l2, 11)})

    # 4. Compare signed local coordinates with an independent algebraic catalogue.
    g_map = {"E_14a1": [4, 1, 18, -23], "E_11a1": [4, -4, -40, -79]}
    weier_map = {"E_14a1": (1, 0, 1, 4, -6), "E_11a1": (0, -1, 1, -10, -20)}
    oc_map = {"E_14a1": oc14, "E_11a1": oc11}
    tate_map = {"E_14a1": tate14, "E_11a1": tate11}

    certified_points = []
    ratios = {}
    for row in CERTIFIED_STARK_HEEGNER_CATALOG:
        cname = row["curve"]
        p = row["p"]
        N0 = row["N0"]
        D = row["D"]
        A, B, C = row["form"]
        f_desc = row["f"]
        oc = oc_map[cname]
        tate = tate_map[cname]
        prec = oc.prec

        T, U = fundamental_pell_unit(D)
        gamma_tau = (((T - B * U) // 2, -C * U), (A * U, (T + B * U) // 2))
        assert gamma_tau[0][0] * gamma_tau[1][1] - gamma_tau[0][1] * gamma_tau[1][0] == 1
        assert gamma_tau[1][0] % N0 == 0

        d0 = D
        f_sq = 1
        while d0 % 4 == 0:
            d0 //= 4
            f_sq *= 2
        Kq = QpQuad(p, d0, prec)
        inv2A = pow(2 * A, -1, Kq.M)
        tau = (((-B) * inv2A) % Kq.M, (f_sq * inv2A) % Kq.M)
        r2 = apply_mat_cusp(gamma_tau, (1, 0))
        J_val = oc.darmon_multiplicative_integral(Kq, (1, 0), r2, tau)
        assert Kq.norm(J_val) == 1

        vx, x_sc, vy, y_sc, eff_t = tate.tate_point(Kq, J_val)
        assert vx == 0
        eff = eff_t
        assert eff == prec
        ratios[p, D] = J_val
        chart = certify_signed_chart(oc, tate, Kq, row, J_val)
        mod_e = p**eff
        assert x_sc[1] % mod_e == 0
        x0 = x_sc[0] % mod_e

        # Verify f(x0) == 0 mod p^eff and simple root f'(x0) != 0 mod p!
        fv = 0
        for coef in f_desc:
            fv = (fv * x0 + coef) % mod_e
        assert fv == 0, f"f(x0) != 0 mod {p}^{eff} for {cname} D={D}!"
        deg = len(f_desc) - 1
        fp_mod_p = 0
        for idx, coef in enumerate(f_desc[:-1]):
            fp_mod_p = (fp_mod_p * (x0 % p) + (deg - idx) * coef) % p
        assert fp_mod_p != 0, f"Non-simple p-adic root for {cname} D={D}!"

        # Independently verify Q-irreducibility via small prime q not dividing lc(f)
        irred_q = None
        if deg >= 2:
            for q_cand in (2, 3, 5, 7, 11, 13):
                if f_desc[0] % q_cand == 0:
                    continue
                if all(sum(c * pow(r, deg - i, q_cand) for i, c in enumerate(f_desc)) % q_cand != 0 for r in range(q_cand)):
                    irred_q = q_cand
                    break
            assert irred_q is not None, f"Failed mod-q irreducibility for {cname} D={D}"

        # Exact discriminant & resultant Galois structure (deg(g) = 3, so Norm(g(alpha)) = Res(f, g) / lc(f)^3!)
        disc, res_fg = _poly_disc_and_res(f_desc, g_map[cname])
        norm_g = Fraction(res_fg, f_desc[0] ** 3)
        disc_sf = _squarefree_core(Fraction(disc)) if deg >= 2 else 1
        norm_sf = _squarefree_core(norm_g)
        if deg == 2:
            assert disc_sf * norm_sf == d0, f"D_8 product mismatch: {disc_sf}*{norm_sf} != {d0}"
            computed_galois = "D_8 (non-abelian quartic)"
        elif deg == 3:
            assert disc_sf == d0 and norm_sf < 0, f"D_12 cubic discriminant mismatch: {disc_sf} != {d0}"
            computed_galois = "D_12 (collinear S_3 cubic)" if cname == "E_11a1" else "D_12 (non-abelian cubic)"
        else:
            computed_galois = f"Genus (Q(sqrt({norm_sf})))"
        assert computed_galois == row["galois"]

        # Two-prime elementary infinite-order certificate!
        inf_wit = find_two_prime_infinite_order_witness(weier_map[cname], f_desc, {2, 7, 11})

        certified_points.append({
            "curve": cname,
            "p": p,
            "D": D,
            "deg_x": deg,
            "form": [A, B, C],
            "pell_T": T,
            "pell_U": U,
            "f_desc": f_desc,
            "irred_prime_q": irred_q,
            "galois": computed_galois,
            "padic_digits_certified": eff,
            "recognition": chart,
            "x_tau_mod_peff": str(x0),
            "f_deriv_x_tau_mod_p": fp_mod_p,
            "disc_f": disc,
            "disc_sf": disc_sf,
            "norm_sf": norm_sf,
            "infinite_order": inf_wit,
        })

    # 5. Narrow-class inversion-orbit census across ALL 6 classes of Cl^+(D) ~= Z/6Z on E_11a1
    #    Under Gal(H_D^+/Q) ~= C_6 |><| C_2, Frob_11 lies in the reflection coset and acts by
    #    class inversion [Q] -> [Q]^{-1}: 2 ambiguous classes yield trivial ratio J == 1, and
    #    4 non-ambiguous classes form 2 inverse pairs J([Q]) * J([Q]^{-1}) == 1 sharing the
    #    unique Q_11-rational root x0 of f(x) = 0.
    orbit_census = []
    for D, f_desc in [
        (316, [4, 45, 86, 2]),
        (321, [3, 13, -58, -47]),
        (469, [268, -259, -2968, -2989]),
        (568, [71, 10, -35, 4]),
    ]:
        forms = narrow_class_forms(D, 11, 1)
        assert len(forms) == 6
        d0 = D // 4 if D % 4 == 0 else D
        f_sq = 2 if D % 4 == 0 else 1
        Kq = QpQuad(11, d0, prec_11)
        eff = prec_11
        mod_e = 11**eff
        Kq_e = QpQuad(11, d0, eff)
        J_list: list[tuple[int, int]] = []
        inv_indices: list[int] = []
        roots_seen = set()
        for (Ap, Bp, Cp), gamma_tau, _, inv_idx in forms:
            inv2A = pow(2 * Ap, -1, Kq.M)
            tau = (((-Bp) * inv2A) % Kq.M, (f_sq * inv2A) % Kq.M)
            J_val = oc11.darmon_multiplicative_integral(Kq, (1, 0), apply_mat_cusp(gamma_tau, (1, 0)), tau)
            J_list.append((J_val[0] % mod_e, J_val[1] % mod_e))
            inv_indices.append(inv_idx)

        # Verify actual class-inversion structure directly from reduced-form cycles!
        ambiguous_classes = [i for i, inv_i in enumerate(inv_indices) if inv_i == i]
        actual_inv_pairs = [(i, inv_i) for i, inv_i in enumerate(inv_indices) if i < inv_i]
        assert len(ambiguous_classes) == 2 and len(actual_inv_pairs) == 2
        for i in ambiguous_classes:
            assert J_list[i] == (1, 0), f"Ambiguous class {i} for D={D} not trivial mod 11^{eff}"
        for i, j in actual_inv_pairs:
            assert inv_indices[j] == i
            assert Kq_e.mul(J_list[i], J_list[j]) == (1, 0), f"Actual inverse pair ({i},{j}) product != 1 for D={D}"
            for idx_c in (i, j):
                vx, x_sc, _, _, _ = tate11.tate_point(Kq, J_list[idx_c])
                assert vx == 0 and x_sc[1] % mod_e == 0
                x0 = x_sc[0] % mod_e
                fv = 0
                for coef in f_desc:
                    fv = (fv * x0 + coef) % mod_e
                assert fv == 0
                roots_seen.add(x0)
        assert len(roots_seen) == 1
        orbit_census.append({
            "D": D,
            "h_plus": 6,
            "symmetry": certify_class_symmetries(D, forms, J_list, Kq, ratios[11, D]),
            "ambiguous_class_indices": ambiguous_classes,
            "actual_inverse_class_pairs": [list(pr) for pr in actual_inv_pairs],
            "trivial_ambiguous_classes": len(ambiguous_classes),
            "nontrivial_inverse_pair_classes": 2 * len(actual_inv_pairs),
            "exact_inverse_pairs_verified": len(actual_inv_pairs),
            "unique_Q11_root_mod": str(next(iter(roots_seen))),
            "verified_mod": f"11^{eff}",
        })

    return {
        "measure_fixed_points": fixed_points,
        "cyclotomic": certify_cyclotomic_branches(),
        "complex_zeros": certify_simple_complex_zeros(),
        "galois_modules": certify_stark_galois(),
        "u14_manin_table_len": len(u14_arr),
        "u11_manin_table_len": len(u11_arr),
        "overconvergent_lifts": {
            "E_14a1": {"p": 7, "prec": prec_14, "farey_edges_R": oc14.R, "iterations": oc14.iterations, "min_moment_val": oc14.min_moment_val, "ord_p_qE": tate14.e, "L_7_mod_p_prec": str(L7_target)},
            "E_11a1": {"p": 11, "prec": prec_11, "farey_edges_R": oc11.R, "iterations": oc11.iterations, "min_moment_val": oc11.min_moment_val, "ord_p_qE": tate11.e, "L_11_mod_p_prec": str(L11_target)},
        },
        "harmonic_invariance": harm_checks,
        "mtt_L_invariants": {
            "E_14a1_p7_twists": mtt14_rows,
            "E_14a1_D_neg43_nonzero_L1": True,
            "E_11a1_p11_chi4_mod5": {"BS_re": bs_re if bs_re < mod11 // 2 else bs_re - mod11, "BS_im": bs_im if bs_im < mod11 // 2 else bs_im - mod11, "L0_zero": True, "ratio_matches_L11": True},
            "E_11a1_double_zero_twists": double_zero_rows,
        },
        "stark_heegner_points_count": len(certified_points),
        "stark_heegner_points": certified_points,
        "inversion_orbit_census_Z6": orbit_census,
    }
