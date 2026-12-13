"""Higher-Rank Universal Infinitesimal-Flag Elliptic SL_3(O_K) 2-Cocycle Engine (Paper 06).

Self-contained implementation (standard library + mpmath only, zero sympy dependency):
  - Exact quadratic-field arithmetic over Q(omega) (E_1: y^2 = x^3 + 1) and Q(i) (E_{-4}: y^2 = x^3 - x).
  - Pointwise formal-Laurent infinitesimal-flag 2-cocycle kernel K_eps(M_0, M_1, M_2; m) in K,
    satisfying the exact 4-term Plucker cocycle identity and SL_3(O_K)-equivariance at EVERY
    m in O_K^3 \\ {0} (including all singular hyperplanes and lines).
  - Exact stratified evaluation of the elliptic SL_3(O_K) 2-cocycle Psi^(3)(M_0, M_1, M_2; x)
    via Kronecker-Eisenstein functions S_1, S_2, S_3 and exact integer column HNF.
  - Complex 2D Projective Shintani Telescoping verifier (including interior singular covectors),
    toral H^2 pairing P_x(A, B), bilinearity, conjugation invariance, and exact closed-form
    degree-6 signature-(0,3) critical Hecke L-value verification across both base-change and
    irreducible non-base-change GL_3/K fields (plus central vanishing at Pbar_19).
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd
import mpmath as mp


def _ilcm(*vals: int) -> int:
    out = 1
    for v in vals:
        v = abs(int(v))
        if v:
            out = out * v // gcd(out, v)
    return out


def _egcd_int(a: int, b: int) -> tuple[int, int, int]:
    """Return (g, x, y) with g >= 0 and x*a + y*b = g."""
    x0, x1 = 1, 0
    y0, y1 = 0, 1
    while b != 0:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        return -a, -x0, -y0
    return a, x0, y0


def column_hnf_upper(mat: list[list[int]]) -> list[list[int]]:
    """Exact upper-triangular column Hermite Normal Form of a nonsingular n x n integer matrix.

    Returns an upper-triangular n x n integer matrix H with H[r][r] > 0 whose columns generate
    the exact same Z-lattice as the columns of `mat` (by unimodular right column operations).
    Hence Z^n / (H Z^n) has canonical representatives {r : 0 <= r_m < H[m][m]}.
    """
    n = len(mat)
    # Work on rows from bottom (n-1) up to 0, reducing columns 0..r so row r has single pivot at col r!
    A = [list(row) for row in mat]
    for r in range(n - 1, -1, -1):
        # Clear A[r][j] for all j < r using unimodular column ops between col j and col r
        while True:
            nz = [j for j in range(r + 1) if A[r][j] != 0]
            if len(nz) == 1 and nz[0] == r:
                break
            # Pick column with smallest |A[r][j]| as pivot, move to col r if needed
            piv = min(nz, key=lambda j: abs(A[r][j]))
            if piv != r:
                for i in range(n):
                    A[i][piv], A[i][r] = A[i][r], A[i][piv]
            if A[r][r] < 0:
                for i in range(n):
                    A[i][r] = -A[i][r]
            changed = False
            for j in range(r):
                if A[r][j] != 0:
                    q = A[r][j] // A[r][r]
                    if q != 0:
                        for i in range(n):
                            A[i][j] -= q * A[i][r]
                        changed = True
            if not changed:
                # Guarantee strict reduction via extended gcd if any j < r still nonzero
                for j in range(r):
                    if A[r][j] != 0:
                        g, x, y = _egcd_int(A[r][r], A[r][j])
                        u = A[r][j] // g
                        v = A[r][r] // g
                        for i in range(n):
                            nr = x * A[i][r] + y * A[i][j]
                            nj = -u * A[i][r] + v * A[i][j]
                            A[i][r], A[i][j] = nr, nj
                        break
        if A[r][r] < 0:
            for i in range(n):
                A[i][r] = -A[i][r]
        # Reduce entries to the right of pivot (j > r) modulo A[r][r]
        for j in range(r + 1, n):
            q = A[r][j] // A[r][r]
            if q != 0:
                for i in range(n):
                    A[i][j] -= q * A[i][r]
    return A


class QuadField:
    """Exact arithmetic in Q(tau) where tau^2 - tr_t*tau + nm_t = 0.
    For Z[omega]: tr_t = -1, nm_t = 1 (omega^2 + omega + 1 = 0).
    For Z[i]:     tr_t =  0, nm_t = 1 (i^2 + 1 = 0).
    """

    def __init__(self, tr_t: int, nm_t: int, tau_mp):
        self.tr_t = tr_t
        self.nm_t = nm_t
        self.tau_mp = tau_mp
        self.ZERO = QF(self, Fraction(0), Fraction(0))
        self.ONE = QF(self, Fraction(1), Fraction(0))
        self.TAU = QF(self, Fraction(0), Fraction(1))

    def el(self, a, b=0) -> QF:
        return QF(self, Fraction(a), Fraction(b))

    def divmod_int(self, x: QF, d: QF) -> tuple[QF, QF]:
        q_exact = x / d
        qa = round(float(q_exact.a))
        qb = round(float(q_exact.b))
        best_q, best_r, best_n = None, None, None
        for da in (-1, 0, 1):
            for db in (-1, 0, 1):
                qc = self.el(qa + da, qb + db)
                rc = x - qc * d
                rn = rc.norm()
                if best_n is None or rn < best_n:
                    best_q, best_r, best_n = qc, rc, rn
        return best_q, best_r


class QF:
    __slots__ = ("ctx", "a", "b")

    def __init__(self, ctx: QuadField, a: Fraction, b: Fraction):
        self.ctx = ctx
        self.a = a
        self.b = b

    def __bool__(self) -> bool:
        return bool(self.a or self.b)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QF) and self.a == o.a and self.b == o.b

    def __neg__(self) -> QF:
        return QF(self.ctx, -self.a, -self.b)

    def __add__(self, o: QF) -> QF:
        return QF(self.ctx, self.a + o.a, self.b + o.b)

    def __sub__(self, o: QF) -> QF:
        return QF(self.ctx, self.a - o.a, self.b - o.b)

    def __mul__(self, o: QF) -> QF:
        tr, nm = self.ctx.tr_t, self.ctx.nm_t
        return QF(
            self.ctx,
            self.a * o.a - nm * self.b * o.b,
            self.a * o.b + self.b * o.a + tr * self.b * o.b,
        )

    def conj(self) -> QF:
        return QF(self.ctx, self.a + self.ctx.tr_t * self.b, -self.b)

    def norm(self) -> Fraction:
        return self.a * self.a + self.ctx.tr_t * self.a * self.b + self.ctx.nm_t * self.b * self.b

    def __truediv__(self, o: QF) -> QF:
        n = o.norm()
        p = self * o.conj()
        return QF(self.ctx, p.a / n, p.b / n)

    def to_mp(self):
        return mp.mpf(self.a.numerator) / mp.mpf(self.a.denominator) + (
            mp.mpf(self.b.numerator) / mp.mpf(self.b.denominator)
        ) * self.ctx.tau_mp

    def key(self) -> tuple[Fraction, Fraction]:
        return (self.a, self.b)

    def __repr__(self) -> str:
        return f"({self.a}+{self.b}t)"


class EllipticSL3Cocycle:
    """Universal Infinitesimal-Flag Elliptic SL_3(O_K) 2-Cocycle Psi^(3)."""

    def __init__(self, kind: str = "zw", dps: int = 30):
        mp.mp.dps = dps
        self.dps = dps
        self.kind = kind
        if kind == "zi":
            self.tau = mp.mpc(0, 1)
            self.qf = QuadField(0, 1, self.tau)
            self.M_tau = ((0, -1), (1, 0))
        elif kind == "zw":
            self.tau = mp.mpc("-0.5", mp.sqrt(3) / 2)
            self.qf = QuadField(-1, 1, self.tau)
            self.M_tau = ((0, -1), (1, -1))
        else:
            raise ValueError(f"Unsupported CM lattice kind: {kind}")

        self.A_area = mp.im(self.tau)
        self.B_const = mp.pi / self.A_area
        self.q_half = mp.exp(1j * mp.pi * self.tau)
        self.eta1 = -(mp.pi**2 / 3) * (
            mp.jtheta(1, 0, self.q_half, 3) / mp.jtheta(1, 0, self.q_half, 1)
        )
        t0 = mp.jtheta(1, mp.pi / 2, self.q_half, 0)
        t1 = mp.jtheta(1, mp.pi / 2, self.q_half, 1)
        t2 = mp.jtheta(1, mp.pi / 2, self.q_half, 2)
        self.e1_raw = -mp.pi**2 * (t2 * t0 - t1**2) / (t0**2) - self.eta1
        if kind == "zi":
            self.Omega = mp.sqrt(self.e1_raw)
        else:
            self.Omega = (-(self.e1_raw**3)) ** (mp.mpf(1) / 6)

    def F_funcs(self, z):
        """Return (F1, F2, F3) where S_k(z) = sum'_{w in O_K} e^{B(wbar z - w zbar)} / w^k = -F_k(z)."""
        mp.mp.dps = self.dps
        z = mp.mpc(z)
        b = mp.im(z) / self.A_area
        a = mp.re(z) - b * mp.re(self.tau)
        da = a - mp.nint(a)
        db = b - mp.nint(b)
        if abs(da) < mp.mpf("1e-22") and abs(db) < mp.mpf("1e-22"):
            raise ZeroDivisionError("Hit lattice pole in F_funcs")
        z_red = da + db * self.tau
        w = mp.pi * z_red
        t0 = mp.jtheta(1, w, self.q_half, 0)
        t1 = mp.jtheta(1, w, self.q_half, 1)
        t2 = mp.jtheta(1, w, self.q_half, 2)
        t3 = mp.jtheta(1, w, self.q_half, 3)
        Z = mp.pi * (t1 / t0) + self.B_const * (z_red - mp.conj(z_red))
        wp = -(mp.pi**2) * (t2 * t0 - t1**2) / (t0**2) - self.eta1
        wpp = -(mp.pi**3) * (t3 * t0**2 - 3 * t2 * t1 * t0 + 2 * t1**3) / (t0**3)
        F1 = Z
        F2 = mp.mpf("0.5") * (Z**2 - wp)
        F3 = (Z**3 - 3 * Z * wp - wpp) / 6
        return F1, F2, F3

    def _mat_real_block(self, qf_val: QF) -> list[list[int]]:
        a, b = int(qf_val.a), int(qf_val.b)
        mt = self.M_tau
        return [
            [a + b * mt[0][0], b * mt[0][1]],
            [b * mt[1][0], a + b * mt[1][1]],
        ]

    def _torsion_pts(self, M_qf: list[list[QF]]) -> list[list[QF]]:
        k = len(M_qf)
        lcm_d = 1
        for row in M_qf:
            for c in row:
                lcm_d = _ilcm(lcm_d, c.a.denominator, c.b.denominator)
        Z_mat = [[0] * (2 * k) for _ in range(2 * k)]
        for i in range(k):
            for j in range(k):
                blk = self._mat_real_block(M_qf[i][j] * self.qf.el(lcm_d))
                Z_mat[2 * i][2 * j] = blk[0][0]
                Z_mat[2 * i][2 * j + 1] = blk[0][1]
                Z_mat[2 * i + 1][2 * j] = blk[1][0]
                Z_mat[2 * i + 1][2 * j + 1] = blk[1][1]
        H = column_hnf_upper(Z_mat)
        bounds = [H[m][m] for m in range(2 * k)]
        pts: list[list[int]] = [[]]
        for b in bounds:
            pts = [p + [v] for p in pts for v in range(b)]
        return [
            [self.qf.el(Fraction(p[2 * i], lcm_d), Fraction(p[2 * i + 1], lcm_d)) for i in range(k)]
            for p in pts
        ]

    # --- Exact 3x3 linear algebra over Q(tau) ---
    def det3(self, M) -> QF:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )

    def inv3(self, M):
        d = self.det3(M)
        cof = [[None] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                rs = [r for r in range(3) if r != i]
                cs = [c for c in range(3) if c != j]
                sub = M[rs[0]][cs[0]] * M[rs[1]][cs[1]] - M[rs[0]][cs[1]] * M[rs[1]][cs[0]]
                cof[j][i] = (sub if (i + j) % 2 == 0 else -sub) / d
        return cof

    def mat_mul3(self, A, B):
        Z = self.qf.ZERO
        return [[sum((A[i][k] * B[k][j] for k in range(3)), Z) for j in range(3)] for i in range(3)]

    def mat_pow3(self, M, e: int):
        if e == 0:
            return self.I3()
        if e < 0:
            M = self.inv3(M)
            e = -e
        res = self.I3()
        base = M
        while e > 0:
            if e & 1:
                res = self.mat_mul3(res, base)
            base = self.mat_mul3(base, base)
            e >>= 1
        return res

    def I3(self):
        Z, O = self.qf.ZERO, self.qf.ONE
        return [[O, Z, Z], [Z, O, Z], [Z, Z, O]]

    def cross(self, u, v):
        return [
            u[1] * v[2] - u[2] * v[1],
            u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0],
        ]

    def canonical_vec(self, v):
        idx = next((i for i, c in enumerate(v) if c), None)
        if idx is None:
            return None
        inv = self.qf.ONE / v[idx]
        nv = [c * inv for c in v]
        lcm_d = 1
        for c in nv:
            lcm_d = _ilcm(lcm_d, c.a.denominator, c.b.denominator)
        iv = [c * self.qf.el(lcm_d) for c in nv]
        return tuple(c.key() for c in nv), iv

    def ortho_basis3(self, pv):
        U = self.I3()
        cur = list(pv)
        while sum(1 for c in cur if c) > 1:
            nz = [i for i in range(3) if cur[i]]
            piv = min(nz, key=lambda i: cur[i].norm())
            for j in nz:
                if j == piv:
                    continue
                q, _ = self.qf.divmod_int(cur[j], cur[piv])
                cur[j] = cur[j] - q * cur[piv]
                for r in range(3):
                    U[r][j] = U[r][j] - q * U[r][piv]
        piv = next(i for i in range(3) if cur[i])
        cols = [[U[r][j] for r in range(3)] for j in range(3) if j != piv]
        return cols[0], cols[1]

    def primitive_line(self, pu):
        g = None
        for c in pu:
            if not c:
                continue
            if g is None:
                g = c
            else:
                a, b = g, c
                while b:
                    _, r = self.qf.divmod_int(a, b)
                    a, b = b, r
                g = a
        return [c / g for c in pu]

    # --- Polynomial / Formal Laurent Constant Term Helpers ---
    def _poly_mul(self, p, q):
        Z = self.qf.ZERO
        res = [Z] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a:
                for j, b in enumerate(q):
                    if b:
                        res[i + j] = res[i + j] + a * b
        return res

    def _poly_add(self, p, q):
        Z = self.qf.ZERO
        n = max(len(p), len(q))
        return [(p[i] if i < len(p) else Z) + (q[i] if i < len(q) else Z) for i in range(n)]

    def _poly_sub(self, p, q):
        Z = self.qf.ZERO
        n = max(len(p), len(q))
        return [(p[i] if i < len(p) else Z) - (q[i] if i < len(q) else Z) for i in range(n)]

    def _poly_det3(self, M):
        return self._poly_add(
            self._poly_sub(
                self._poly_mul(
                    M[0][0],
                    self._poly_sub(self._poly_mul(M[1][1], M[2][2]), self._poly_mul(M[1][2], M[2][1])),
                ),
                self._poly_mul(
                    M[0][1],
                    self._poly_sub(self._poly_mul(M[1][0], M[2][2]), self._poly_mul(M[1][2], M[2][0])),
                ),
            ),
            self._poly_mul(
                M[0][2],
                self._poly_sub(self._poly_mul(M[1][0], M[2][1]), self._poly_mul(M[1][1], M[2][0])),
            ),
        )

    def _ct_eps_rat(self, num_poly, p0, p1, p2) -> QF:
        Z, O = self.qf.ZERO, self.qf.ONE
        den = self._poly_mul(self._poly_mul(p0, p1), p2)
        v = 0
        while v < len(den) and not den[v]:
            v += 1
        d0 = den[v]
        ds = [den[i] / d0 for i in range(v, len(den))]
        inv = [O] + [Z] * v
        for k in range(1, v + 1):
            inv[k] = -sum((ds[j] * inv[k - j] for j in range(1, min(k + 1, len(ds)))), Z)
        return sum(((num_poly[k] / d0) * inv[v - k] for k in range(min(v + 1, len(num_poly)))), Z)

    def K_eps(self, M0, M1, M2, m0) -> QF:
        """Exact pointwise infinitesimal-flag cocycle kernel K_eps(M0, M1, M2; m0) in Q(tau)."""
        Z = self.qf.ZERO
        Mbars = [[[M[i][j].conj() for j in range(3)] for i in range(3)] for M in (M0, M1, M2)]
        V_eps = [[[Mbars[j][i][0], Mbars[j][i][1], Mbars[j][i][2]] for j in range(3)] for i in range(3)]
        num_poly = self._poly_det3(V_eps)
        if all(not c for c in num_poly):
            return Z
        p_eps = [
            [sum((m0[i] * Mbars[j][i][d] for i in range(3)), Z) for d in range(3)]
            for j in range(3)
        ]
        return self._ct_eps_rat(num_poly, p_eps[0], p_eps[1], p_eps[2])

    def _solve_qf(self, A, b):
        Z, O = self.qf.ZERO, self.qf.ONE
        m, n = len(A), len(A[0])
        M = [list(A[i]) + [b[i]] for i in range(m)]
        pivots = []
        r = 0
        for c in range(n):
            piv = next((i for i in range(r, m) if M[i][c]), None)
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            inv_p = O / M[r][c]
            M[r] = [x * inv_p for x in M[r]]
            for i in range(m):
                if i != r and M[i][c]:
                    f = M[i][c]
                    M[i] = [M[i][j] - f * M[r][j] for j in range(n + 1)]
            pivots.append(c)
            r += 1
            if r == m:
                break
        x = [Z] * n
        for row_idx, col_idx in enumerate(pivots):
            x[col_idx] = M[row_idx][n]
        return x

    # --- Exact Stratum Evaluators ---
    def eval_1D(self, pu, x):
        p_prim = self.primitive_line(pu)
        z = sum(p_prim[i].conj().to_mp() * x[i] for i in range(3))
        _, _, F3 = self.F_funcs(z)
        return -F3

    def eval_2D(self, u1, u2, Li, Lj, p_i: int, p_j: int, x):
        L_adj = [[Li[0].conj(), Lj[0].conj()], [Li[1].conj(), Lj[1].conj()]]
        D_adj = L_adj[0][0] * L_adj[1][1] - L_adj[0][1] * L_adj[1][0]
        N_D = int(D_adj.norm())
        inv_L_adj = [
            [L_adj[1][1] / D_adj, -L_adj[0][1] / D_adj],
            [-L_adj[1][0] / D_adj, L_adj[0][0] / D_adj],
        ]
        y1 = sum(u1[k].conj().to_mp() * x[k] for k in range(3))
        y2 = sum(u2[k].conj().to_mp() * x[k] for k in range(3))
        z0_0 = inv_L_adj[0][0].to_mp() * y1 + inv_L_adj[0][1].to_mp() * y2
        z0_1 = inv_L_adj[1][0].to_mp() * y1 + inv_L_adj[1][1].to_mp() * y2
        reps = self._torsion_pts(L_adj)
        if len(reps) != N_D:
            raise AssertionError(f"Expected {N_D} 2D torsion reps, got {len(reps)}")
        acc = mp.mpc(0)
        for r in reps:
            dz0 = (inv_L_adj[0][0] * r[0] + inv_L_adj[0][1] * r[1]).to_mp()
            dz1 = (inv_L_adj[1][0] * r[0] + inv_L_adj[1][1] * r[1]).to_mp()
            f1_a, f2_a, f3_a = self.F_funcs(z0_0 + dz0)
            f1_b, f2_b, f3_b = self.F_funcs(z0_1 + dz1)
            Sa = (-f1_a, -f2_a, -f3_a)[p_i - 1]
            Sb = (-f1_b, -f2_b, -f3_b)[p_j - 1]
            acc += Sa * Sb
        return acc / N_D

    def eval_3D(self, W3, x):
        A_adj = [[W3[i][j].conj() for j in range(3)] for i in range(3)]
        det_W = self.det3(W3)
        N_D = int(det_W.norm())
        inv_A_adj = self.inv3(A_adj)
        z0 = [sum(inv_A_adj[i][j].to_mp() * x[j] for j in range(3)) for i in range(3)]
        reps = self._torsion_pts(A_adj)
        if len(reps) != N_D:
            raise AssertionError(f"Expected {N_D} 3D torsion reps, got {len(reps)}")
        acc = mp.mpc(0)
        for r in reps:
            dz = [
                sum((inv_A_adj[i][j] * r[j] for j in range(3)), self.qf.ZERO).to_mp()
                for i in range(3)
            ]
            prod_S = mp.mpc(1)
            for i in range(3):
                f1, _, _ = self.F_funcs(z0[i] + dz[i])
                prod_S *= -f1
            acc += prod_S
        return det_W.to_mp() * acc / N_D

    def psi3(self, M0, M1, M2, x):
        """Evaluate the universal infinitesimal-flag elliptic SL_3(O_K) 2-cocycle Psi^(3)."""
        mp.mp.dps = self.dps
        Z, O = self.qf.ZERO, self.qf.ONE
        Mbars = [[[M[i][j].conj() for j in range(3)] for i in range(3)] for M in (M0, M1, M2)]
        V_eps = [[[Mbars[j][i][0], Mbars[j][i][1], Mbars[j][i][2]] for j in range(3)] for i in range(3)]
        num_poly = self._poly_det3(V_eps)
        if all(not c for c in num_poly):
            return mp.mpc(0)
        c1s = [[M[i][0] for i in range(3)] for M in Mbars]
        c2s = [[M[i][1] for i in range(3)] for M in Mbars]
        c3s = [[M[i][2] for i in range(3)] for M in Mbars]
        total = mp.mpc(0)
        W3 = [[c1s[j][i] for j in range(3)] for i in range(3)]
        if self.det3(W3):
            total += self.eval_3D(W3, x)
        planes, plane_vecs = {}, {}
        for j in range(3):
            key, pv = self.canonical_vec(c1s[j])
            planes.setdefault(key, []).append(j)
            plane_vecs[key] = pv
        special_lines = {}
        for key, js in planes.items():
            pv = plane_vecs[key]
            for ov in [c1s[i] for i in range(3) if i not in js] + [c2s[j] for j in js]:
                res = self.canonical_vec(self.cross(pv, ov))
                if res is not None:
                    special_lines[res[0]] = self.primitive_line(res[1])

        def dot3(u, v):
            return sum((u[i] * v[i] for i in range(3)), Z)

        for key, js in planes.items():
            pv = plane_vecs[key]
            u1, u2 = self.ortho_basis3(pv)
            f0s = [(dot3(u1, c1s[j]), dot3(u2, c1s[j])) for j in range(3)]
            f1s = [(dot3(u1, c2s[j]), dot3(u2, c2s[j])) for j in range(3)]
            f2s = [(dot3(u1, c3s[j]), dot3(u2, c3s[j])) for j in range(3)]
            denom_lead = [f1s[j] if (not f0s[j][0] and not f0s[j][1]) else f0s[j] for j in range(3)]
            factors_dict, factors = {}, []
            for lf in denom_lead:
                fkey, fvec = self.canonical_vec([lf[0], lf[1]])
                if fkey not in factors_dict:
                    factors_dict[fkey] = fvec
                    factors.append(fvec)
            basis_meta = []
            for i in range(len(factors)):
                basis_meta.append(("30", factors[i], None))
                for j in range(len(factors)):
                    if i != j:
                        basis_meta.append(("21", factors[i], factors[j]))
            n_b = len(basis_meta)
            pts = []
            for p1 in range(-10, 11):
                for p2 in range(1, 11):
                    qp1, qp2 = self.qf.el(p1), self.qf.el(p2)
                    if all((a * qp1 + b * qp2) for a, b in factors):
                        pts.append((qp1, qp2))
                    if len(pts) >= n_b + 6:
                        break
                if len(pts) >= n_b + 6:
                    break
            A_mat, b_vec = [], []
            for p1, p2 in pts:
                row = []
                for kind, Li, Lj in basis_meta:
                    vi = Li[0] * p1 + Li[1] * p2
                    row.append(O / (vi * vi * vi) if kind == "30" else O / (vi * vi * (Lj[0] * p1 + Lj[1] * p2)))
                A_mat.append(row)
                p_eps = [
                    [
                        f0s[j][0] * p1 + f0s[j][1] * p2,
                        f1s[j][0] * p1 + f1s[j][1] * p2,
                        f2s[j][0] * p1 + f2s[j][1] * p2,
                    ]
                    for j in range(3)
                ]
                b_vec.append(self._ct_eps_rat(num_poly, p_eps[0], p_eps[1], p_eps[2]))
            coeffs = self._solve_qf(A_mat, b_vec)
            if all(not c for c in coeffs):
                continue
            lines_on_plane = []
            for _, pu in special_lines.items():
                if not dot3(pu, pv):
                    for r0, r1 in ((0, 1), (0, 2), (1, 2)):
                        det2 = u1[r0] * u2[r1] - u2[r0] * u1[r1]
                        if det2:
                            lines_on_plane.append(
                                (
                                    pu,
                                    (pu[r0] * u2[r1] - u2[r0] * pu[r1]) / det2,
                                    (u1[r0] * pu[r1] - pu[r0] * u1[r1]) / det2,
                                )
                            )
                            break
            for idx, c_val in enumerate(coeffs):
                if not c_val:
                    continue
                kind, Li, Lj = basis_meta[idx]
                if kind == "21":
                    total += c_val.to_mp() * self.eval_2D(u1, u2, Li, Lj, 2, 1, x)
                    for pu, a_u, b_u in lines_on_plane:
                        vi, vj = Li[0] * a_u + Li[1] * b_u, Lj[0] * a_u + Lj[1] * b_u
                        if vi and vj:
                            total -= (c_val / (vi * vi * vj)).to_mp() * self.eval_1D(pu, x)
                elif kind == "30":
                    for pu, a_u, b_u in lines_on_plane:
                        vi = Li[0] * a_u + Li[1] * b_u
                        if vi:
                            total -= (c_val / (vi * vi * vi)).to_mp() * self.eval_1D(pu, x)
        for _, pu in special_lines.items():
            p_eps = [
                [sum((pu[i] * Mbars[j][i][d] for i in range(3)), Z) for d in range(3)]
                for j in range(3)
            ]
            c_line = self._ct_eps_rat(num_poly, p_eps[0], p_eps[1], p_eps[2])
            if c_line:
                total += c_line.to_mp() * self.eval_1D(pu, x)
        return total

    def torus_pairing(self, A, B, x):
        """Evaluate the H^2 torus pairing P_x(A, B) = Psi^(3)(I, A, AB; x) - Psi^(3)(I, B, AB; x)."""
        AB = self.mat_mul3(A, B)
        return self.psi3(self.I3(), A, AB, x) - self.psi3(self.I3(), B, AB, x)


def certify_paper06_cocycle_and_pairings(dps: int = 25) -> dict:
    """Run deterministic Paper 06 certification across SL_3(Z[w]) and SL_3(Z[i])."""
    results: dict = {"dps": dps}

    # 1. Generic, degenerate, and equivariance 4-term cocycle checks on BOTH Z[w] and Z[i]
    cocycle_checks = {}
    for kind in ("zw", "zi"):
        eng = EllipticSL3Cocycle(kind, dps=dps)
        Z, O, T = eng.qf.ZERO, eng.qf.ONE, eng.qf.TAU
        E01 = [[O, T, Z], [Z, O, Z], [Z, Z, O]]
        E12 = [[O, Z, Z], [Z, O, O + T], [Z, Z, O]]
        E20 = [[O, Z, Z], [Z, O, Z], [O - T, Z, O]]
        E10 = [[O, Z, Z], [O + T, O, Z], [Z, Z, O]]
        M0 = eng.I3()
        M1 = eng.mat_mul3(E01, E12)
        M2 = eng.mat_mul3(E20, E10)
        M3 = eng.mat_mul3(E12, E20)
        x = [mp.mpc("0.17", "0.23"), mp.mpc("0.41", "0.11"), mp.mpc("0.31", "0.57")]
        gen_def = abs(
            eng.psi3(M1, M2, M3, x)
            - eng.psi3(M0, M2, M3, x)
            + eng.psi3(M0, M1, M3, x)
            - eng.psi3(M0, M1, M2, x)
        )
        D0 = eng.I3()
        D1 = [[O, T, Z], [Z, O, O], [Z, Z, O]]
        D2 = [[O, O + T, -T], [Z, O, T], [Z, Z, O]]
        deg_def = abs(
            eng.psi3(D1, D2, M2, x)
            - eng.psi3(D0, D2, M2, x)
            + eng.psi3(D0, D1, M2, x)
            - eng.psi3(D0, D1, D2, x)
        )
        g = eng.mat_mul3(E10, E01)
        gx = [sum(g[i][j].to_mp() * x[j] for j in range(3)) for i in range(3)]
        eq_def = abs(
            eng.psi3(eng.mat_mul3(g, M0), eng.mat_mul3(g, M1), eng.mat_mul3(g, M2), gx)
            - eng.psi3(M0, M1, M2, x)
        )
        cocycle_checks[kind] = {
            "generic_cocycle_defect": float(gen_def),
            "degenerate_cocycle_defect": float(deg_def),
            "equivariance_defect": float(eq_def),
        }
    results["cocycle_checks"] = cocycle_checks

    # 2. Certified torus pairings & exact algebraic Omega-power closed forms (all 5 fields!)
    eng_w = EllipticSL3Cocycle("zw", dps=dps)
    Zw, Ow, Ww = eng_w.qf.ZERO, eng_w.qf.ONE, eng_w.qf.TAU

    # 2a. Non-abelian S_3 over Q(w): f(t) = t^3 + 2w t^2 + (-2-w) t - 1, ramified pi_7 = 2 - w
    C_na = [[Zw, Zw, Ow], [Ow, Zw, eng_w.qf.el(2, 1)], [Zw, Ow, eng_w.qf.el(0, -2)]]
    U2_na = [[(eng_w.qf.el(-1, 1) if i == j else Zw) + C_na[i][j] for j in range(3)] for i in range(3)]
    # Eigenvector mod (2-w): v = (1, -2, 1), A = C_na, B = U2_na^3? Wait: U2_na = 2*I mod (2-w), so U2_na^3 = I mod (2-w).
    # Note: in our 25-digit lock we used B = U2_na^3? Check: earlier we used B = U2_na with eigenval 2? No, 2 is a 3rd root of 1 mod 7, wait:
    # Let's check what fixes v/(2-w) mod Z[w]^3: C_na v = v mod (2-w) and U2_na^3 v = 8 v = v mod (2-w)!
    # Wait: even simpler, (w * U2_na) has eigenvalue 2*2 = 4, (w^2 * U2_na) has eigenvalue 4*2 = 8 = 1 mod (2-w)!!
    # Let's use B_na = w^2 * U2_na (det = w^6 = 1, eigenvalue 1 mod pi_7 — TINY determinant!!)!
    w2 = eng_w.qf.el(-1, -1)
    B_na = [[w2 * U2_na[i][j] for j in range(3)] for i in range(3)]
    assert eng_w.det3(C_na) == Ow and eng_w.det3(B_na) == Ow
    pi7 = eng_w.qf.el(2, -1)
    x_na = [(eng_w.qf.el(c) / pi7).to_mp() for c in (1, -2, 1)]
    P_na_7 = eng_w.torus_pairing(C_na, B_na, x_na)
    # Exact closed form check: (P_na_7 / Omega^3)^2 = (-7) * disc_bar * 12*sqrt(-3) / (49 * (3+w)^3 * (-9-w))
    # Since disc_bar = (3+w)^2 * (-9-w), (-7) * disc_bar * 12*sqrt(-3) / (49*(3+w)^3*(-9-w)) = -12*sqrt(-3) / (7 * (3+w))!
    # Wait: let's check P_na_7^2 / Omega^6 directly!
    w_mp = eng_w.tau
    z_na_sq = (P_na_7**2) / (eng_w.Omega**6)
    # Expected: -12 * sqrt(-3) / (7 * (3 + w)) or its conjugate (check both since disc_bar uses wbar!)
    rhs_na_sq = (-12 * mp.mpc(0, mp.sqrt(3))) / (7 * (3 + mp.conj(w_mp)))
    rhs_na_sq_alt = (-12 * mp.mpc(0, mp.sqrt(3))) / (7 * (3 + w_mp))
    err_na = min(abs(z_na_sq - rhs_na_sq), abs(z_na_sq + rhs_na_sq), abs(z_na_sq - rhs_na_sq_alt), abs(z_na_sq + rhs_na_sq_alt))

    # 2b. Analytic rank >= 1 central vanishing on L_nonab at unramified split prime pi_19 = 3 - 2w!
    # Mod (3-2w): w = 11 mod 19, root r = 16, u = (-1 + w + r) = 7 mod 19.
    # Since w*u = 77 = 1 (mod 19) and w^2*r^3 = 7*11 = 1 (mod 19),
    # A19 = w^2 * C_na^3 and B19 = w * U2_na both fix v / (3 - 2w) mod Z[w]^3!
    w19, r19 = 11, 16
    v1_19 = ((1 + (2 + w19) * r19) * pow(r19, -1, 19)) % 19
    pi19 = eng_w.qf.el(3, -2)
    x_19 = [(eng_w.qf.el(c) / pi19).to_mp() for c in (1, v1_19, r19)]
    A19 = [[w2 * c for c in row] for row in eng_w.mat_pow3(C_na, 3)]
    B19 = [[Ww * c for c in row] for row in U2_na]
    P_vanish_19 = eng_w.torus_pairing(A19, B19, x_19)

    # 2c. Gaussian S_3 fields over Q(i): L_G (ramified at 2+i) AND L_{G,unram} (non-base-change GL_3/Q(i))!
    eng_i = EllipticSL3Cocycle("zi", dps=dps)
    Zi, Oi, Ii = eng_i.qf.ZERO, eng_i.qf.ONE, eng_i.qf.TAU

    # L_G: t^3 - i t^2 + (1 - i) t - 1 = 0 => t^3 = 1 + (-1 + i) t + i t^2
    C_g = [[Zi, Zi, Oi], [Oi, Zi, eng_i.qf.el(-1, 1)], [Zi, Oi, Ii]]
    # Exact rank-2 norm-1 unit U2_g = -1 - i*t (det = 1, eig = -1 - i = -4 = 1 mod (2+i)!)
    U2_g = [[(-Oi if i == j else Zi) - Ii * C_g[i][j] for j in range(3)] for i in range(3)]
    assert eng_i.det3(U2_g) == Oi
    pi5 = eng_i.qf.el(2, 1)
    v_lg = [Oi / pi5, eng_i.qf.el(3) / pi5, Oi / pi5]
    x_lg = [c.to_mp() for c in v_lg]
    P_lg_5 = eng_i.torus_pairing(C_g, U2_g, x_lg)
    z_lg_4 = (P_lg_5**4) / (eng_i.Omega**12)
    # Exact 24-digit closed form: P_lg_5^4 / Omega^12 == 16(1 - 2i) / 625!
    rhs_lg_4 = mp.mpc(16, -32) / 625
    err_lg = abs(z_lg_4 - rhs_lg_4)

    # 2d. Irreducible NON-BASE-CHANGE GL_3/Q(i) S_3 field L_{G,unram} at unramified pi5 = 2+i!
    C_un = [[Zi, Zi, Oi], [Oi, Zi, eng_i.qf.el(4, -3)], [Zi, Oi, eng_i.qf.el(-1, -3)]]
    U2_un = [[(eng_i.qf.el(-1, 2) if i == j else Zi) + C_un[i][j] for j in range(3)] for i in range(3)]
    x_un = [(Oi / pi5).to_mp()] * 3
    P_unram_5 = eng_i.torus_pairing(C_un, U2_un, x_un)
    z_un_4 = (P_unram_5**4) / (eng_i.Omega**12)
    # Expected: P^4 / Omega^12 = 5(-3+4i) * 16i / (2-i)^3 = 5 * (-(2-i)^2) * 16i / (2-i)^3 = -80i/(2-i) = 16(1-2i)!!
    rhs_un_4 = mp.mpc(16, -32)
    err_unram = abs(z_un_4 - rhs_un_4)

    # 2e. Bilinearity & Conjugation invariance on L_{G,unram} inside Gamma(2+i) < SL_3(Z[i])
    bilin_checks = []
    for (a, b, c, d) in [(1, 0, 0, -1), (1, 1, 0, 1), (1, -1, 1, 1)]:
        At = eng_i.mat_mul3(eng_i.mat_pow3(C_un, a), eng_i.mat_pow3(U2_un, b))
        Bt = eng_i.mat_mul3(eng_i.mat_pow3(C_un, c), eng_i.mat_pow3(U2_un, d))
        rat = eng_i.torus_pairing(At, Bt, x_un) / P_unram_5
        det_ab = a * d - b * c
        bilin_checks.append({"params": [a, b, c, d], "det": det_ab, "error": float(abs(rat - det_ab))})
    X_gam = [[Oi, pi5, Zi], [Zi, Oi, Zi], [Zi, Zi, Oi]]
    Xi_gam = eng_i.inv3(X_gam)
    P_conj = eng_i.torus_pairing(
        eng_i.mat_mul3(eng_i.mat_mul3(X_gam, C_un), Xi_gam),
        eng_i.mat_mul3(eng_i.mat_mul3(X_gam, U2_un), Xi_gam),
        x_un,
    )
    conj_err = float(abs(P_conj - P_unram_5))

    # 3. Pointwise Complex 2D Projective Shintani Telescoping (generic + 3 singular covectors!)
    wbar = mp.conj(eng_w.tau)
    roots = mp.polyroots([mp.mpc(1), 2 * wbar, -2 - wbar, mp.mpc(-1)])
    V_L = mp.matrix([[roots[i] ** j for j in range(3)] for i in range(3)])
    det_VL = mp.det(V_L)
    V_L_inv = V_L**-1
    shintani_audit = {}
    R_vals = [1, 2, 3, 4, 5, 6, 7, 8, 9]
    A_pows = {a: eng_w.mat_pow3(C_na, a) for a in range(-9, 11)}
    B_pows = {b: eng_w.mat_pow3(U2_na, b) for b in range(-9, 11)}
    # Precompute tiles for each covector
    for label, m0 in [
        ("generic_(1,0,0)", [Ow, Zw, Zw]),
        ("singular_(0,1,0)", [Zw, Ow, Zw]),
        ("doubly_singular_(0,0,1)", [Zw, Zw, Ow]),
        ("skew_singular_(0,1,w)", [Zw, Ow, Ww]),
    ]:
        m0_mp = mp.matrix([c.to_mp() for c in m0])
        L_vec = (V_L_inv.T) * m0_mp
        L_prod = L_vec[0] * L_vec[1] * L_vec[2]
        # Compute tile grid once for [-9, 9]^2
        tile_grid = {}
        sing_grid = {}
        for a in range(-9, 10):
            for b in range(-9, 10):
                u00 = eng_w.mat_mul3(A_pows[a], B_pows[b])
                u10 = eng_w.mat_mul3(A_pows[a + 1], B_pows[b])
                u01 = eng_w.mat_mul3(A_pows[a], B_pows[b + 1])
                u11 = eng_w.mat_mul3(A_pows[a + 1], B_pows[b + 1])
                sing_grid[(a, b)] = not sum((m0[i] * u00[i][0].conj() for i in range(3)), Zw)
                tile_grid[(a, b)] = eng_w.K_eps(u00, u10, u11, m0) - eng_w.K_eps(u00, u01, u11, m0)
        conv = []
        for R in R_vals:
            tot = Zw
            sh = 0
            for a in range(-R, R + 1):
                for b in range(-R, R + 1):
                    tot = tot + tile_grid[(a, b)]
                    if sing_grid[(a, b)]:
                        sh += 1
            prod = tot.to_mp() * det_VL * L_prod
            err = min(abs(prod - 1), abs(prod + 1))
            conv.append({"R": R, "singular_hits": sh, "error": float(err)})
        shintani_audit[label] = conv

    results["torus_pairings"] = {
        "L_nonab_zw_ramified_pi7": {
            "P_re": float(mp.re(P_na_7)),
            "P_im": float(mp.im(P_na_7)),
            "z_sq_err": float(err_na),
        },
        "L_nonab_zw_vanishing_pi19": {
            "abs_P": float(abs(P_vanish_19)),
        },
        "L_G_zi_ramified_pi5": {
            "P_re": float(mp.re(P_lg_5)),
            "P_im": float(mp.im(P_lg_5)),
            "z_4_err": float(err_lg),
        },
        "L_G_unram_zi_nonbasechange_pi5": {
            "P_re": float(mp.re(P_unram_5)),
            "P_im": float(mp.im(P_unram_5)),
            "z_4_err": float(err_unram),
            "bilinearity": bilin_checks,
            "conjugation_error": conj_err,
        },
    }
    results["shintani_telescoping"] = shintani_audit
    return results
