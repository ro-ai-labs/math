#!/usr/bin/env python3
"""Extension-field Weil descent on E(F_{p^n}): y^2 = x^3 + 7 using our conic norm
formulation and msolve (F4+FGLM+FLINT).

For k = n = 3 on E(F_{p^3}):
  - Target R = (r, y_R) in E(F_{p^3}).
  - Normalized divisor function in L(4O): a(X) + b_0 * Y, a(X) = X^2 + a_1*X + a_0,
    with a_0 = y_R*b_0 - r^2 - a_1*r (vanishing at -R = (r, -y_R)).
  - Norm N(X) = a(X)^2 - (X^3 + 7)*b_0^2 = (X - r)*C(X), where C(X) is monic cubic.
  - Weil descent condition C(X) in F_p[X] gives 6 QUADRATIC equations in 6 F_p variables
    (u0, u1, u2, v0, v1, v2) where a_1 = sum u_i z^i, b_0 = sum v_i z^i.
  - Degree is CONSTANT (= 2), independent of p!

Also tests k = n = 4 on E(F_{p^4}) (L(5O): a(X)=X^2+a1*X+a0, b(X)=b1*X+b0? Wait:
for k=4, N has degree 5, so L(5O) has a(X)=a2*X^2+a1*X+a0, b(X)=X+b0 -> monic X^5!
3 free F_{p^4} vars (a2, a1, b0) -> 12 F_p vars, 12 quadratic equations!).
"""
import ast
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parent
MSOLVE_BIN = ROOT / '.mamba_solvers/bin/msolve'
sys.path.insert(0, str(ROOT / '.pylibs'))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

from flint import nmod_poly


class ExtField:
    """F_{p^n} = F_p[z] / (mod_poly(z)), represented as length-n lists of ints mod p."""
    def __init__(self, p, mod_coeffs):
        self.p = int(p)
        self.n = len(mod_coeffs) - 1
        assert mod_coeffs[-1] % p == 1
        self.mod = [c % p for c in mod_coeffs]
        self.flint_mod = nmod_poly(self.mod, p)
        self.zero = [0] * self.n
        self.one = [1] + [0] * (self.n - 1)

    def add(self, a, b):
        p = self.p
        return [(x + y) % p for x, y in zip(a, b)]

    def sub(self, a, b):
        p = self.p
        return [(x - y) % p for x, y in zip(a, b)]

    def neg(self, a):
        p = self.p
        return [(-x) % p for x in a]

    def scale(self, a, c):
        p = self.p
        c %= p
        return [(x * c) % p for x in a]

    def mul(self, a, b):
        p, n = self.p, self.n
        prod = [0] * (2 * n - 1)
        for i, ai in enumerate(a):
            if not ai:
                continue
            for j, bj in enumerate(b):
                prod[i + j] = (prod[i + j] + ai * bj) % p
        for deg in range(2 * n - 2, n - 1, -1):
            lead = prod[deg]
            if lead:
                for j in range(n):
                    prod[deg - n + j] = (prod[deg - n + j] - lead * self.mod[j]) % p
        return prod[:n]

    def inv(self, a):
        assert any(a), 'Division by zero in ExtField'
        g, s, _ = nmod_poly(a, self.p).xgcd(self.flint_mod)
        assert g.degree() == 0
        c_inv = pow(int(g[0]), -1, self.p)
        res = [(int(s[i]) * c_inv) % self.p for i in range(self.n)]
        return res

    def pow(self, a, e):
        res = list(self.one)
        base = list(a)
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            e >>= 1
            if e:
                base = self.mul(base, base)
        return res

    def is_zero(self, a):
        return not any(a)

    def from_fp(self, c):
        return [c % self.p] + [0] * (self.n - 1)

    def sqrt(self, a):
        """Tonelli-Shanks / polynomial root-finding for y^2 = a in F_{p^n}."""
        if self.is_zero(a):
            return list(self.zero)
        q = self.p ** self.n
        if self.pow(a, (q - 1) // 2) != self.one:
            return None
        # Cantor-Zassenhaus on Y^2 - a over F_{p^n}:
        # Simple Tonelli-Shanks in F_q!
        s = 0
        t = q - 1
        while t % 2 == 0:
            t //= 2
            s += 1
        if s == 1:
            return self.pow(a, (q + 1) // 4)
        # Find quadratic nonresidue z_nr in F_q
        rng = random.Random(12345 + self.p + self.n)
        while True:
            nr = [rng.randrange(self.p) for _ in range(self.n)]
            if any(nr) and self.pow(nr, (q - 1) // 2) == self.neg(self.one):
                break
        c = self.pow(nr, t)
        r = self.pow(a, (t + 1) // 2)
        b = self.pow(a, t)
        m = s
        while b != self.one:
            # Find least i >= 1 with b^(2^i) == 1
            tmp = b
            i = 0
            while tmp != self.one:
                tmp = self.mul(tmp, tmp)
                i += 1
            gs = self.pow(c, 1 << (m - i - 1))
            r = self.mul(r, gs)
            c = self.mul(gs, gs)
            b = self.mul(b, c)
            m = i
        assert self.mul(r, r) == a
        return r


class ExtCurve:
    """E(F_{p^n}): y^2 = x^3 + 7."""
    def __init__(self, F: ExtField):
        self.F = F
        self.seven = F.from_fp(7)

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        F = self.F
        return F.mul(y, y) == F.add(F.mul(F.mul(x, x), x), self.seven)

    def neg(self, P):
        return None if P is None else (P[0], self.F.neg(P[1]))

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        F = self.F
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if F.is_zero(F.add(y1, y2)):
                return None
            # Doubling: lam = 3*x1^2 / (2*y1)
            num = F.scale(F.mul(x1, x1), 3)
            den = F.scale(y1, 2)
            lam = F.mul(num, F.inv(den))
        else:
            lam = F.mul(F.sub(y2, y1), F.inv(F.sub(x2, x1)))
        x3 = F.sub(F.sub(F.mul(lam, lam), x1), x2)
        y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
        return (x3, y3)

    def sum_points(self, pts):
        acc = None
        for P in pts:
            acc = self.add(acc, P)
        return acc


def find_irreducible(p, n):
    """Find a sparse monic irreducible polynomial of degree n over F_p."""
    for c0 in range(1, 200):
        coeffs = [c0 % p] + [0] * (n - 1) + [1]
        poly = nmod_poly(coeffs, p)
        if len(poly.factor()[1]) == 1 and poly.factor()[1][0][1] == 1:
            return coeffs
    for c1 in range(1, 50):
        for c0 in range(1, 50):
            coeffs = [c0 % p, c1 % p] + [0] * (n - 2) + [1]
            poly = nmod_poly(coeffs, p)
            if len(poly.factor()[1]) == 1 and poly.factor()[1][0][1] == 1:
                return coeffs
    raise RuntimeError(f'No irreducible found for p={p}, n={n}')


# --- Symbolic quadratic polynomial arithmetic over F_p ---

def poly_add(a, b, p):
    out = dict(a)
    for k, v in b.items():
        nv = (out.get(k, 0) + v) % p
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly_scale(a, c, p):
    c %= p
    if not c:
        return {}
    return {k: (v * c) % p for k, v in a.items() if (v * c) % p}


def poly_mul(a, b, p):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            # k1, k2 are sorted tuples of variable names
            key = tuple(sorted(k1 + k2))
            nv = (out.get(key, 0) + v1 * v2) % p
            if nv:
                out[key] = nv
            elif key in out:
                del out[key]
    return out


def fmt_mon_poly(d):
    if not d:
        return '0'
    parts = []
    for key, val in d.items():
        if not key:
            parts.append(str(val))
        else:
            # group powers
            counts = {}
            for vn in key:
                counts[vn] = counts.get(vn, 0) + 1
            mons = [vn if e == 1 else f'{vn}^{e}' for vn, e in counts.items()]
            mstr = '*'.join(mons)
            parts.append(mstr if val == 1 else f'{val}*{mstr}')
    return ' + '.join(parts)


# Extension-field element whose n coordinates are symbolic polynomials in F_p[vars]
def ext_sym_add(F: ExtField, A, B):
    return [poly_add(a, b, F.p) for a, b in zip(A, B)]


def ext_sym_sub(F: ExtField, A, B):
    return [poly_add(a, poly_scale(b, F.p - 1, F.p), F.p) for a, b in zip(A, B)]


def ext_sym_scale_const(F: ExtField, A, c_ext):
    """Multiply symbolic ext element A by constant ext element c_ext."""
    p, n = F.p, F.n
    prod = [{} for _ in range(2 * n - 1)]
    for i in range(n):
        if not A[i]:
            continue
        for j in range(n):
            if not c_ext[j]:
                continue
            prod[i + j] = poly_add(prod[i + j], poly_scale(A[i], c_ext[j], p), p)
    for deg in range(2 * n - 2, n - 1, -1):
        lead = prod[deg]
        if lead:
            for j in range(n):
                if F.mod[j]:
                    prod[deg - n + j] = poly_add(
                        prod[deg - n + j], poly_scale(lead, (-F.mod[j]) % p, p), p
                    )
    return prod[:n]


def ext_sym_mul(F: ExtField, A, B):
    p, n = F.p, F.n
    prod = [{} for _ in range(2 * n - 1)]
    for i in range(n):
        if not A[i]:
            continue
        for j in range(n):
            if not B[j]:
                continue
            prod[i + j] = poly_add(prod[i + j], poly_mul(A[i], B[j], p), p)
    for deg in range(2 * n - 2, n - 1, -1):
        lead = prod[deg]
        if lead:
            for j in range(n):
                if F.mod[j]:
                    prod[deg - n + j] = poly_add(
                        prod[deg - n + j], poly_scale(lead, (-F.mod[j]) % p, p), p
                    )
    return prod[:n]


def ext_const_sym(c_ext):
    return [{(): v} if v else {} for v in c_ext]


def parse_msolve_rur(txt, p):
    clean = txt.strip()
    if clean.endswith(':'):
        clean = clean[:-1]
    data = ast.literal_eval(clean)
    if data == [-1]:
        return 'unsat', []
    if data[0] != 0:
        return f'pos_dim_{data[0]}', []
    payload = data[1]
    nvars = payload[1]
    linform = payload[4]
    block_list = payload[5]
    components = block_list[1:] if isinstance(block_list[0], int) else [block_list]
    sols = []
    for comp in components:
        _, elim_coeffs = comp[0]
        _, denom_coeffs = comp[1]
        param_polys = [entry[0][1] for entry in comp[2]]
        roots = nmod_poly([c % p for c in elim_coeffs], p).roots()
        for root, _ in roots:
            t_val = int(root)
            den = 0
            for c in reversed(denom_coeffs):
                den = (den * t_val + c) % p
            if den == 0:
                continue
            inv_den = pow(den, -1, p)
            xs = []
            for pc in param_polys:
                val = 0
                for c in reversed(pc):
                    val = (val * t_val + c) % p
                xs.append((-val * inv_den) % p)
            last_coeff = linform[-1] % p
            rem = (t_val - sum(linform[i] * xs[i] for i in range(nvars - 1))) % p
            x_last = (rem * pow(last_coeff, -1, p)) % p
            sols.append(xs + [x_last])
    return 'zero_dim', sols


def solve_weil_k3(F: ExtField, curve: ExtCurve, target, threads=1, timeout=15.0):
    """Solve 3-point Weil descent P1 + P2 + P3 = target on E(F_{p^3}) with x(P_i) in F_p."""
    assert F.n == 3
    p = F.p
    r, yR = target
    t0 = perf_counter()

    # 6 scalar variables in F_p: u0, u1, u2 (for a1) and v0, v1, v2 (for b0)
    vnames = ['u0', 'u1', 'u2', 'v0', 'v1', 'v2']
    a1 = [{('u0',): 1}, {('u1',): 1}, {('u2',): 1}]
    b0 = [{('v0',): 1}, {('v1',): 1}, {('v2',): 1}]

    # a0 = yR*b0 - r^2 - a1*r
    r2 = F.mul(r, r)
    a0 = ext_sym_sub(
        F,
        ext_sym_sub(F, ext_sym_scale_const(F, b0, yR), ext_const_sym(r2)),
        ext_sym_scale_const(F, a1, r),
    )

    # Norm N(X) = (X^2 + a1*X + a0)^2 - (X^3 + 7)*b0^2
    # n3 = 2*a1 - b0^2
    # n2 = a1^2 + 2*a0
    # n1 = 2*a1*a0
    b0_sq = ext_sym_mul(F, b0, b0)
    a1_sq = ext_sym_mul(F, a1, a1)
    two_a1 = [poly_scale(c, 2, p) for c in a1]
    two_a0 = [poly_scale(c, 2, p) for c in a0]
    n3 = ext_sym_sub(F, two_a1, b0_sq)
    n2 = ext_sym_add(F, a1_sq, two_a0)
    n1 = [poly_scale(c, 2, p) for c in ext_sym_mul(F, a1, a0)]

    # Synthetic division by (X - r):
    c2 = ext_sym_add(F, n3, ext_const_sym(r))
    c1 = ext_sym_add(F, n2, ext_sym_scale_const(F, c2, r))
    c0 = ext_sym_add(F, n1, ext_sym_scale_const(F, c1, r))

    # Weil descent condition: C(X) in F_p[X] <=> z^1 and z^2 coords of c2, c1, c0 vanish!
    eqs = [c2[1], c2[2], c1[1], c1[2], c0[1], c0[2]]
    degs = [max((len(k) for k in eq), default=0) for eq in eqs]
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in eqs) + '\n'
    t_build = perf_counter() - t0

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        t_ms0 = perf_counter()
        proc = subprocess.run(
            [str(MSOLVE_BIN), '-t', str(threads), '-f', str(inp), '-o', str(out)],
            capture_output=True, text=True, timeout=timeout,
        )
        t_ms = perf_counter() - t_ms0
        txt = out.read_text() if out.exists() else ''

    t_v0 = perf_counter()
    kind, sols = parse_msolve_rur(txt, p)
    verified_pts = None
    verified_c = None
    for sol in sols:
        a1_val = sol[:3]
        b0_val = sol[3:]
        if F.is_zero(b0_val):
            continue
        a0_val = F.sub(F.sub(F.mul(yR, b0_val), r2), F.mul(a1_val, r))
        n3_v = F.sub(F.scale(a1_val, 2), F.mul(b0_val, b0_val))
        n2_v = F.add(F.mul(a1_val, a1_val), F.scale(a0_val, 2))
        n1_v = F.scale(F.mul(a1_val, a0_val), 2)
        c2_v = F.add(n3_v, r)
        c1_v = F.add(n2_v, F.mul(r, c2_v))
        c0_v = F.add(n1_v, F.mul(r, c1_v))
        # Confirm C in F_p[X]
        if c2_v[1:] != [0, 0] or c1_v[1:] != [0, 0] or c0_v[1:] != [0, 0]:
            continue
        cc_fp = [c0_v[0], c1_v[0], c2_v[0], 1]
        rts = nmod_poly(cc_fp, p).roots()
        if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
            continue
        b0_inv = F.inv(b0_val)
        pts = []
        ok = True
        for rt, _ in rts:
            x_fp = int(rt)
            x_ext = F.from_fp(x_fp)
            # y = -(x^2 + a1*x + a0) / b0
            ax = F.add(F.add(F.from_fp((x_fp * x_fp) % p), F.scale(a1_val, x_fp)), a0_val)
            y_ext = F.mul(F.neg(ax), b0_inv)
            P = (x_ext, y_ext)
            if not curve.on_curve(P):
                ok = False
                break
            pts.append(P)
        if ok and curve.sum_points(pts) == target:
            verified_pts = pts
            verified_c = cc_fp
            break
    t_v = perf_counter() - t_v0

    return {
        'status': 'sat' if verified_pts is not None else ('unsat' if kind in ('unsat', 'zero_dim') else kind),
        'rur_kind': kind,
        'fp_sols': len(sols),
        'eq_degs': degs,
        'build_s': t_build,
        'msolve_s': t_ms,
        'verify_s': t_v,
        'total_s': perf_counter() - t0,
        'verified': verified_pts is not None,
        'cubic_fp': verified_c,
    }


def main():
    results = {'n3_scaling': [], 'n3_random_hit_rate': []}

    print('=== 1. WEIL DESCENT ON E(F_{p^3}) (k=3, 6 QUADRATIC EQS IN 6 VARS) ===', flush=True)
    print('Testing planted SAT targets from 21-bit up to 90-bit elliptic curves!', flush=True)
    for p in (101, 1009, 10007, 100003, 1000003, 100000007, 1000000007):
        mod_coeffs = find_irreducible(p, 3)
        F = ExtField(p, mod_coeffs)
        curve = ExtCurve(F)
        rng = random.Random(20261204 + p)

        # Sample 3 distinct F_p x-coordinates that lift to E(F_{p^3}) (in fact to E(F_p)!)
        pts = []
        used_x = set()
        while len(pts) < 3:
            x = rng.randrange(1, p)
            if x in used_x:
                continue
            rhs = (x * x * x + 7) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y_rts = nmod_poly([(-rhs) % p, 0, 1], p).roots()
                y = int(y_rts[0][0])
                if rng.randrange(2):
                    y = (-y) % p
                # Also lift via F_{p^3} when rhs is non-square? For n=3 odd, F_p-squares = F_{p^3}-squares!
                P = (F.from_fp(x), F.from_fp(y))
                assert curve.on_curve(P)
                used_x.add(x)
                pts.append(P)
        # Wait: if all 3 points are in E(F_p), their sum is in E(F_p)!
        # To get a GENUINE target R in E(F_{p^3}) \ E(F_p), we need at least one non-F_p y?
        # WAIT: for n=3 (odd), x in F_p => x^3+7 in F_p => square in F_{p^3} iff square in F_p!
        # So to cover E(F_{p^3}), the factor base uses a 1-dim F_p-subspace V = F_p * z (or F_p + F_p*z)!
        # Let's check! If x in {a + c*z : a in F_p} (affine line in F_{p^3}), then x^3 + 7 is in F_{p^3} \ F_p,
        # so its y-coordinates lie in F_{p^3} \ F_p and their sums cover ALL of E(F_{p^3})!
        # Let's shift X -> X + z so the factor base is {a + z : a in F_p} (still C(X-z) in F_p[X]!).
        pts = []
        used_a = set()
        z_elem = [0, 1, 0]
        while len(pts) < 3:
            a = rng.randrange(1, p)
            if a in used_a:
                continue
            x_ext = [a, 1, 0]  # x = a + z
            rhs = F.add(F.mul(F.mul(x_ext, x_ext), x_ext), curve.seven)
            y_ext = F.sqrt(rhs)
            if y_ext is not None and not F.is_zero(y_ext):
                if rng.randrange(2):
                    y_ext = F.neg(y_ext)
                P = (x_ext, y_ext)
                assert curve.on_curve(P)
                used_a.add(a)
                pts.append(P)
        target = curve.sum_points(pts)
        assert target is not None and curve.on_curve(target)
        # Shift target x-coordinate by -z so the factor base becomes F_p!
        # Wait: shifting x -> x - z changes the curve equation y^2 = (x'+z)^3 + 7!
        # Better: keep y^2 = x^3 + 7 and require C(X + z) in F_p[X], i.e. C_shifted(U) = prod(U - a_i) in F_p[U]
        # where U = X - z, so X = U + z!
        # Then N(U + z) = (U - (r - z)) * C_shifted(U) with C_shifted(U) in F_p[U]!
        r_sh = F.sub(target[0], z_elem)
        yR = target[1]

        # Build shifted Weil descent system: a(U) = U^2 + a1*U + a0, b(U) = b0,
        # N(U) = a(U)^2 - ((U + z)^3 + 7) * b0^2 = (U - r_sh) * C_shifted(U)
        # Note (U + z)^3 + 7 = U^3 + 3z*U^2 + 3z^2*U + (z^3 + 7).
        t0 = perf_counter()
        vnames = ['u0', 'u1', 'u2', 'v0', 'v1', 'v2']
        a1 = [{('u0',): 1}, {('u1',): 1}, {('u2',): 1}]
        b0 = [{('v0',): 1}, {('v1',): 1}, {('v2',): 1}]
        r2 = F.mul(r_sh, r_sh)
        a0 = ext_sym_sub(
            F,
            ext_sym_sub(F, ext_sym_scale_const(F, b0, yR), ext_const_sym(r2)),
            ext_sym_scale_const(F, a1, r_sh),
        )
        b0_sq = ext_sym_mul(F, b0, b0)
        a1_sq = ext_sym_mul(F, a1, a1)
        three_z = [0, 3 % p, 0]
        three_z2 = [0, 0, 3 % p]
        n3 = ext_sym_sub(F, [poly_scale(c, 2, p) for c in a1], b0_sq)
        n2 = ext_sym_sub(F, ext_sym_add(F, a1_sq, [poly_scale(c, 2, p) for c in a0]),
                         ext_sym_scale_const(F, b0_sq, three_z))
        n1 = ext_sym_sub(F, [poly_scale(c, 2, p) for c in ext_sym_mul(F, a1, a0)],
                         ext_sym_scale_const(F, b0_sq, three_z2))
        c2 = ext_sym_add(F, n3, ext_const_sym(r_sh))
        c1 = ext_sym_add(F, n2, ext_sym_scale_const(F, c2, r_sh))
        c0 = ext_sym_add(F, n1, ext_sym_scale_const(F, c1, r_sh))
        eqs = [c2[1], c2[2], c1[1], c1[2], c0[1], c0[2]]
        ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in eqs) + '\n'
        t_build = perf_counter() - t0

        with tempfile.TemporaryDirectory() as td:
            inp = Path(td) / 'in.ms'
            out = Path(td) / 'out.ms'
            inp.write_text(ms_text)
            t_ms0 = perf_counter()
            subprocess.run(
                [str(MSOLVE_BIN), '-t', '1', '-f', str(inp), '-o', str(out)],
                capture_output=True, text=True, timeout=15.0, check=True,
            )
            t_ms = perf_counter() - t_ms0
            txt = out.read_text()

        t_v0 = perf_counter()
        kind, sols = parse_msolve_rur(txt, p)
        verified = False
        for sol in sols:
            a1_v, b0_v = sol[:3], sol[3:]
            if F.is_zero(b0_v):
                continue
            a0_v = F.sub(F.sub(F.mul(yR, b0_v), r2), F.mul(a1_v, r_sh))
            b0_sq_v = F.mul(b0_v, b0_v)
            n3_v = F.sub(F.scale(a1_v, 2), b0_sq_v)
            n2_v = F.sub(F.add(F.mul(a1_v, a1_v), F.scale(a0_v, 2)), F.mul(b0_sq_v, three_z))
            n1_v = F.sub(F.scale(F.mul(a1_v, a0_v), 2), F.mul(b0_sq_v, three_z2))
            c2_v = F.add(n3_v, r_sh)
            c1_v = F.add(n2_v, F.mul(r_sh, c2_v))
            c0_v = F.add(n1_v, F.mul(r_sh, c1_v))
            if c2_v[1:] != [0, 0] or c1_v[1:] != [0, 0] or c0_v[1:] != [0, 0]:
                continue
            cc_fp = [c0_v[0], c1_v[0], c2_v[0], 1]
            rts = nmod_poly(cc_fp, p).roots()
            if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
                continue
            b0_inv = F.inv(b0_v)
            rec_pts = []
            ok = True
            for rt, _ in rts:
                a_fp = int(rt)
                x_ext = [a_fp, 1, 0]
                au = F.add(F.add(F.from_fp((a_fp * a_fp) % p), F.scale(a1_v, a_fp)), a0_v)
                y_ext = F.mul(F.neg(au), b0_inv)
                P = (x_ext, y_ext)
                if not curve.on_curve(P):
                    ok = False
                    break
                rec_pts.append(P)
            if ok and curve.sum_points(rec_pts) == target:
                verified = True
                break
        t_v = perf_counter() - t_v0
        q_bits = (p ** 3).bit_length()
        row = {
            'p': p, 'p_bits': p.bit_length(), 'q_bits': q_bits,
            'rur_kind': kind, 'fp_sols': len(sols), 'verified': verified,
            'build_s': t_build, 'msolve_1t_s': t_ms, 'verify_s': t_v,
            'total_s': t_build + t_ms + t_v,
        }
        results['n3_scaling'].append(row)
        print(
            f"p={p:10d} E(F_{{p^3}}) ~{q_bits:2d}-bit | "
            f"verified={verified} fp_sols={len(sols)} | "
            f"build={t_build*1000:.2f}ms msolve_1t={t_ms*1000:6.2f}ms verify={t_v*1000:.2f}ms "
            f"total={row['total_s']*1000:6.2f}ms",
            flush=True,
        )

    print('\n=== 2. UNIFORM RANDOM TARGETS ON 90-BIT E(F_{p^3}), p=1000000007 (20 trials) ===', flush=True)
    p = 1000000007
    mod_coeffs = find_irreducible(p, 3)
    F = ExtField(p, mod_coeffs)
    curve = ExtCurve(F)
    rng = random.Random(99999)
    z_elem = [0, 1, 0]
    three_z = [0, 3 % p, 0]
    three_z2 = [0, 0, 3 % p]
    hits = 0
    times = []
    for trial in range(20):
        # Sample a completely uniform random point R in E(F_{p^3})!
        while True:
            rx = [rng.randrange(p) for _ in range(3)]
            rhs = F.add(F.mul(F.mul(rx, rx), rx), curve.seven)
            ry = F.sqrt(rhs)
            if ry is not None and not F.is_zero(ry):
                if rng.randrange(2):
                    ry = F.neg(ry)
                target = (rx, ry)
                break
        r_sh = F.sub(target[0], z_elem)
        yR = target[1]
        t0 = perf_counter()
        vnames = ['u0', 'u1', 'u2', 'v0', 'v1', 'v2']
        a1 = [{('u0',): 1}, {('u1',): 1}, {('u2',): 1}]
        b0 = [{('v0',): 1}, {('v1',): 1}, {('v2',): 1}]
        r2 = F.mul(r_sh, r_sh)
        a0 = ext_sym_sub(
            F,
            ext_sym_sub(F, ext_sym_scale_const(F, b0, yR), ext_const_sym(r2)),
            ext_sym_scale_const(F, a1, r_sh),
        )
        b0_sq = ext_sym_mul(F, b0, b0)
        a1_sq = ext_sym_mul(F, a1, a1)
        n3 = ext_sym_sub(F, [poly_scale(c, 2, p) for c in a1], b0_sq)
        n2 = ext_sym_sub(F, ext_sym_add(F, a1_sq, [poly_scale(c, 2, p) for c in a0]),
                         ext_sym_scale_const(F, b0_sq, three_z))
        n1 = ext_sym_sub(F, [poly_scale(c, 2, p) for c in ext_sym_mul(F, a1, a0)],
                         ext_sym_scale_const(F, b0_sq, three_z2))
        c2 = ext_sym_add(F, n3, ext_const_sym(r_sh))
        c1 = ext_sym_add(F, n2, ext_sym_scale_const(F, c2, r_sh))
        c0 = ext_sym_add(F, n1, ext_sym_scale_const(F, c1, r_sh))
        eqs = [c2[1], c2[2], c1[1], c1[2], c0[1], c0[2]]
        ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in eqs) + '\n'
        with tempfile.TemporaryDirectory() as td:
            inp = Path(td) / 'in.ms'
            out = Path(td) / 'out.ms'
            inp.write_text(ms_text)
            subprocess.run(
                [str(MSOLVE_BIN), '-t', '1', '-f', str(inp), '-o', str(out)],
                capture_output=True, text=True, timeout=15.0, check=True,
            )
            txt = out.read_text()
        kind, sols = parse_msolve_rur(txt, p)
        verified = False
        for sol in sols:
            a1_v, b0_v = sol[:3], sol[3:]
            if F.is_zero(b0_v):
                continue
            a0_v = F.sub(F.sub(F.mul(yR, b0_v), r2), F.mul(a1_v, r_sh))
            b0_sq_v = F.mul(b0_v, b0_v)
            n3_v = F.sub(F.scale(a1_v, 2), b0_sq_v)
            n2_v = F.sub(F.add(F.mul(a1_v, a1_v), F.scale(a0_v, 2)), F.mul(b0_sq_v, three_z))
            n1_v = F.sub(F.scale(F.mul(a1_v, a0_v), 2), F.mul(b0_sq_v, three_z2))
            c2_v = F.add(n3_v, r_sh)
            c1_v = F.add(n2_v, F.mul(r_sh, c2_v))
            c0_v = F.add(n1_v, F.mul(r_sh, c1_v))
            if c2_v[1:] != [0, 0] or c1_v[1:] != [0, 0] or c0_v[1:] != [0, 0]:
                continue
            cc_fp = [c0_v[0], c1_v[0], c2_v[0], 1]
            rts = nmod_poly(cc_fp, p).roots()
            if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
                continue
            b0_inv = F.inv(b0_v)
            rec_pts = []
            ok = True
            for rt, _ in rts:
                a_fp = int(rt)
                x_ext = [a_fp, 1, 0]
                au = F.add(F.add(F.from_fp((a_fp * a_fp) % p), F.scale(a1_v, a_fp)), a0_v)
                y_ext = F.mul(F.neg(au), b0_inv)
                P = (x_ext, y_ext)
                if not curve.on_curve(P):
                    ok = False
                    break
                rec_pts.append(P)
            if ok and curve.sum_points(rec_pts) == target:
                verified = True
                break
        dt = perf_counter() - t0
        times.append(dt)
        if verified:
            hits += 1
        results['n3_random_hit_rate'].append({
            'trial': trial, 'fp_sols': len(sols), 'verified': verified, 'total_s': dt,
        })
    print(
        f'90-bit E(F_{{p^3}}) uniform random targets: {hits}/20 decomposed ({hits*5}%) '
        f'| avg={sum(times)/len(times)*1000:.2f}ms/target (vs expected ~1/6 = 16.7% hit rate)',
        flush=True,
    )

    dest = ROOT / 'weil_descent_results.json'
    dest.write_text(json.dumps(results, indent=2) + '\n')
    print(f'Saved {dest}', flush=True)


if __name__ == '__main__':
    main()
