#!/usr/bin/env python3
"""
Exact Q_81 (= Q_3[x]/(f(x))) 3-adic arithmetic, exact Frobenius inversion (4 is a 3-adic UNIT!),
exact log_3 / exp_3 on Q_81, AND 100% BLIND DEGREE-8 CM MINIMAL POLYNOMIAL SYNTHESIS
from a 3-adic Gross-Stark integral in Q_81 / 3^B Z_81!
"""
import math
import time
import numpy as np


class Q81Field:
    """Exact arithmetic in Z_3[x]/(f(x)) mod 3^K for any monic deg-4 poly f irreducible mod 3."""
    def __init__(self, poly, K=20):
        assert len(poly) == 5 and poly[0] == 1
        self.poly = list(poly)
        self.K = K
        self.MOD = 3 ** K
        self.c = [(-x) % self.MOD for x in reversed(poly[1:])]  # x^4 = c[0] + c[1] x + c[2] x^2 + c[3] x^3
        # Compute exact Frobenius sigma(x) = alpha_frob in Z_81 (unique root of f(y) == 0 mod 3^K with y == x^3 mod 3)!
        self.frob_x = self._compute_frob_x()
        # Precompute powers sigma(x)^k (k=0..3) -> 4x4 Frobenius matrix mod 3^K!
        p0 = (1, 0, 0, 0)
        p1 = self.frob_x
        p2 = self.mul(p1, p1)
        p3 = self.mul(p2, p1)
        self.frob_cols = [p0, p1, p2, p3]
        # Verify sigma^4(x) == x mod 3^K!
        sx = self.frob(p1)
        s2x = self.frob(sx)
        s3x = self.frob(s2x)
        assert s3x == (0, 1, 0, 0), f"Frobenius order != 4: {s3x}"

    def add(self, a, b):
        M = self.MOD
        return ((a[0]+b[0])%M, (a[1]+b[1])%M, (a[2]+b[2])%M, (a[3]+b[3])%M)

    def sub(self, a, b):
        M = self.MOD
        return ((a[0]-b[0])%M, (a[1]-b[1])%M, (a[2]-b[2])%M, (a[3]-b[3])%M)

    def scale(self, s, a):
        M = self.MOD
        s %= M
        return ((s*a[0])%M, (s*a[1])%M, (s*a[2])%M, (s*a[3])%M)

    def mul(self, a, b):
        M = self.MOD
        r = [0] * 7
        for i in range(4):
            ai = a[i]
            if not ai: continue
            for j in range(4):
                r[i + j] += ai * b[j]
        c0, c1, c2, c3 = self.c
        for deg in (6, 5, 4):
            v = r[deg] % M
            if v:
                r[deg - 4] += v * c0
                r[deg - 3] += v * c1
                r[deg - 2] += v * c2
                r[deg - 1] += v * c3
        return (r[0]%M, r[1]%M, r[2]%M, r[3]%M)

    def pow_elem(self, a, e):
        res = (1, 0, 0, 0)
        base = a
        while e > 0:
            if e & 1: res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a):
        """Exact inverse of a unit in Z_81^x mod 3^K via F_81 inverse + Newton lifting!"""
        # F_81 inverse: a^{79} mod 3 (since |F_81^x| = 80)!
        a3 = tuple(x % 3 for x in a)
        assert any(a3), f"Not a 3-adic unit: {a}"
        # Compute a3^79 mod 3
        inv_cur = (1, 0, 0, 0)
        base = a3
        e = 79
        while e > 0:
            if e & 1: inv_cur = tuple(x % 3 for x in self.mul(inv_cur, base))
            base = tuple(x % 3 for x in self.mul(base, base))
            e >>= 1
        assert tuple(x % 3 for x in self.mul(a3, inv_cur)) == (1, 0, 0, 0)
        # Newton lift: y <- y * (2 - a * y) mod 3^K!
        two = (2, 0, 0, 0)
        for _ in range(6):  # 3 -> 3^2 -> 3^4 -> 3^8 -> 3^16 -> 3^32 -> 3^64
            inv_cur = self.mul(inv_cur, self.sub(two, self.mul(a, inv_cur)))
        assert self.mul(a, inv_cur) == (1, 0, 0, 0)
        return inv_cur

    def _compute_frob_x(self):
        # Start with y_0 = x^3 mod 3, Newton lift f(y) == 0 mod 3^K!
        y = (0, 0, 0, 1)
        for _ in range(6):
            # Evaluate f(y) and f'(y)
            y2 = self.mul(y, y)
            y3 = self.mul(y2, y)
            y4 = self.mul(y3, y)
            _, b1, b2, b3, b4 = self.poly
            fy = self.add(y4, self.add(self.scale(b1, y3), self.add(self.scale(b2, y2), self.add(self.scale(b3, y), (b4 % self.MOD, 0, 0, 0)))))
            dfy = self.add(self.scale(4, y3), self.add(self.scale(3*b1, y2), self.add(self.scale(2*b2, y), (b3 % self.MOD, 0, 0, 0))))
            y = self.sub(y, self.mul(fy, self.inv(dfy)))
        return y

    def frob(self, a):
        M = self.MOD
        c0, c1, c2, c3 = self.frob_cols
        return tuple(
            (a[0]*c0[k] + a[1]*c1[k] + a[2]*c2[k] + a[3]*c3[k]) % M
            for k in range(4)
        )

    def trace(self, a):
        s1 = self.frob(a); s2 = self.frob(s1); s3 = self.frob(s2)
        return self.add(self.add(a, s1), self.add(s2, s3))

    def inv_1_minus_frob(self, w):
        """Exact canonical inversion of (1 - sigma) z = w for w in ker(Tr_{Q_81/Q_3}):
        z = (1/4) * (3w + 2 sigma(w) + sigma^2(w))! (4 is a 3-adic UNIT -> ZERO precision loss!)
        """
        assert self.trace(w) == (0, 0, 0, 0), f"Not trace-zero: Tr={self.trace(w)}"
        sw = self.frob(w)
        s2w = self.frob(sw)
        num = self.add(self.scale(3, w), self.add(self.scale(2, sw), s2w))
        inv4 = pow(4, -1, self.MOD)
        return self.scale(inv4, num)

    def v3_elem(self, a, cap=None):
        if cap is None: cap = self.K
        mv = cap
        for x in a:
            x %= self.MOD
            if x != 0:
                v = 0
                while x % 3 == 0 and v < mv:
                    v += 1; x //= 3
                if v < mv: mv = v
                if mv == 0: return 0
        return mv

    def log3(self, a):
        """Exact 3-adic Iwasawa logarithm log_3(a) for any unit a in Z_81^x mod 3^K.
        Computes a^80 = 1 + 3*z using unit-only modular division:
          log_3(1 + 3*z) = sum_{n>=1} (-1)^{n-1} * 3^{n - v_3(n)} * (n / 3^{v_3(n)})^{-1} * z^n (mod 3^K).
        Since n - v_3(n) >= n - floor(log_3(n)), every term with n >= 2*K + 2 vanishes mod 3^K!
        """
        a80 = self.pow_elem(a, 80)
        z_raw = self.sub(a80, (1, 0, 0, 0))
        assert all(x % 3 == 0 for x in z_raw), f"a^80 - 1 not div by 3: {z_raw}"
        z = tuple(x // 3 for x in z_raw)
        acc = (0, 0, 0, 0)
        zp = (1, 0, 0, 0)
        max_n = 2 * self.K + 4
        for n in range(1, max_n):
            zp = self.mul(zp, z)
            vn = 0
            tn = n
            while tn % 3 == 0:
                vn += 1
                tn //= 3
            exp3 = n - vn
            if exp3 < self.K:
                c = ((3 ** exp3) * pow(tn, -1, self.MOD)) % self.MOD
                if n % 2 == 0:
                    c = (self.MOD - c) % self.MOD
                acc = self.add(acc, self.scale(c, zp))
        inv80 = pow(80, -1, self.MOD)
        return self.scale(inv80, acc)

    def exp3(self, w):
        """Exact 3-adic exponential exp_3(w) for v_3(w) >= 1 mod 3^K via unit-only division:
          w = 3*z => exp_3(w) = sum_{n=0}^{2K-1} 3^{n - v_3(n!)} * (n! / 3^{v_3(n!)})^{-1} * z^n (mod 3^K).
        By Legendre's formula, n - v_3(n!) > n/2, so n >= 2*K vanishes identically mod 3^K!
        """
        assert all(x % 3 == 0 for x in w), f"exp_3 needs v_3 >= 1, got {self.v3_elem(w)}"
        z = tuple(x // 3 for x in w)
        acc = (1, 0, 0, 0)
        zp = (1, 0, 0, 0)
        fact_u = 1
        fact_v3 = 0
        for n in range(1, 2 * self.K + 2):
            zp = self.mul(zp, z)
            tn = n
            while tn % 3 == 0:
                fact_v3 += 1
                tn //= 3
            fact_u = (fact_u * tn) % self.MOD
            exp3 = n - fact_v3
            if exp3 < self.K:
                c = ((3 ** exp3) * pow(fact_u, -1, self.MOD)) % self.MOD
                acc = self.add(acc, self.scale(c, zp))
        return acc

    def sqrt_m1(self):
        """Find canonical sqrt(-1) in Z_81 mod 3^K!"""
        import itertools
        # Find i_0 mod 3
        i0 = None
        for v in itertools.product(range(3), repeat=4):
            if tuple(x % 3 for x in self.mul(v, v)) == (2, 0, 0, 0):
                i0 = v; break
        assert i0 is not None
        y = i0
        inv2 = pow(2, -1, self.MOD)
        for _ in range(6):
            # y <- y - (y^2 + 1) / (2 y)
            num = self.add(self.mul(y, y), (1, 0, 0, 0))
            den = self.scale(2, y)
            y = self.sub(y, self.mul(num, self.inv(den)))
        assert self.mul(y, y) == (self.MOD - 1, 0, 0, 0)
        return y


def blind_synthesize_deg8_cm_q81(poly, log_u_mod, B3, e_range=(1, 2, 3, 4), max_coeff=10**8):
    """100% BLIND degree-8 palindromic CM minimal polynomial recovery from ONLY `B3` ternary digits of
    log_3(u) in Q_81 (where u = u_GS is a pure 3-unit of a CM quadratic extension H/K with 3 inert in K)!
    Remember: for a pure 3-unit u with leading coeff 3^{4e} (or 3^{2e}):
      w_e = 3^{e_val} * u + 3^{e_val} * u^{-1}  lies in O_K (Wait: for u = pi_3 / pi_3bar where N_{H/K}(pi_3) = 3^k * unit,
      3^k * (u + u^{-1}) is an ALGEBRAIC INTEGER in O_K of degree 4, so its minimal polynomial over Q is monic deg 4:
      P_4(T) = T^4 + c_3 T^3 + c_2 T^2 + c_1 T + c_0 in Z[T]!)
    Equivalently: u + u^{-1} = 2*cosh(log_3(u)) mod 3^{B3} (up to Teichmuller root of unity zeta in mu_80(Z_81)!!)!
    WAIT A SECOND!
    Since log_3(zeta * u) = log_3(u) for ALL 80 roots of unity zeta in mu_80(Z_81),
    we reconstruct u_1 = exp_3(log_u) mod 3^{B3} (which equals u up to a root of unity zeta in mu_80!),
    loop over the 40 unordered pairs {zeta, zeta^{-1}} (actually only 40 values of zeta in mu_80 / {+/-1},
    since replacing u -> -u just negates T -> -T!), form:
      t_cand = zeta * u_1 + zeta^{-1} * u_1^{-1}  in Z_81 mod 3^{B3}  (actually 3^e * t_cand!),
    and run 5D LLL on the lattice [1, t, t^2, t^3, t^4] mod 3^{B3} in Z_81 (4*B3 ternary digits = 6.34*B3 bits!)
    to find the exact monic degree-4 real-subfield minimal polynomial P_4(T) in Z[T],
    which IMMEDIATELY expands to the exact palindromic degree-8 minimal polynomial:
      P_8(Y) = Y^4 * P_4(3^e * (Y + Y^{-1})) / ... -> primitive irreducible palindromic deg-8 poly in Z[Y]!!
    """
    import flint
    F = Q81Field(poly, B3)
    M = F.MOD
    assert F.v3_elem(log_u_mod) >= 1, "log_u must have v_3 >= 1!"
    u1 = F.exp3(tuple(x % M for x in log_u_mod))
    u1_inv = F.inv(u1)

    # Generate all 80 Teichmuller roots of unity mu_80 in Z_81 mod 3^{B3}:
    # Take any generator g of F_81^x, lift via g <- g^{81} (or g^{3^k}) -> exact Teichmuller rep!
    # Simpler: find primitive element g of F_81^x (order 80 mod 3), lift g_teich = g^{3^{B3}} mod 3^{B3}!
    import itertools
    def order_mod3(v):
        cur = (1, 0, 0, 0)
        for k in range(1, 81):
            cur = tuple(x % 3 for x in F.mul(cur, v))
            if cur == (1, 0, 0, 0): return k
        return -1
    g0 = None
    for v in itertools.product(range(3), repeat=4):
        if any(v) and order_mod3(v) == 80:
            g0 = v; break
    assert g0 is not None
    # Teichmuller lift: iterate y <- y^{81}? No: y^{3^{B3}} has y^{80} == 1 mod 3^{B3}!
    # Actually: y <- y - (y^80 - 1) / (80 y^79) Newton lifts in 4 steps!
    gt = g0
    for _ in range(5):
        g79 = F.pow_elem(gt, 79)
        g80 = F.mul(g79, gt)
        gt = F.sub(gt, F.mul(F.sub(g80, (1, 0, 0, 0)), F.inv(F.scale(80, g79))))
    assert F.pow_elem(gt, 80) == (1, 0, 0, 0)

    # Generate the 40 distinct powers gt^k (k = 0..39; k+40 just negates t -> -t!)
    zetas = [(1, 0, 0, 0)]
    for _ in range(39):
        zetas.append(F.mul(zetas[-1], gt))

    hits = []
    seen_polys = set()
    # We test u = 3^{e_val} * (zeta*u1) + 3^{-e_val} * (zeta*u1)^{-1}? Wait:
    # For a pure 3-unit u with v_{P_3}(u) = e_val > 0 and v_{P_3bar}(u) = -e_val:
    # Since (3) = P_3 * P_3bar, u itself is 3^{e_val} * unit_at_P3 (Wait: in Q_81, embed via P_3bar so u is a 3-adic unit?
    # NO!! In K_{P_3} = Q_81, v_3(pi_3) = 1 and v_3(pi_3bar) = 0, so v_3(u) = v_3(pi_3 / pi_3bar) = +1 (or +h)!!
    # WAIT A SECOND!! CHECK THAT!!
    # Look at D=16448: 81 Y^8 - 108 Y^7 + ... + 81 = 0!
    # Look at the Newton polygon of 81 Y^8 - 108 Y^7 + 36 Y^6 + 108 Y^5 - 134 Y^4 + 108 Y^3 + 36 Y^2 - 108 Y + 81 at p = 3:
    #   v_3(coeffs) = [4, 3, 2, 3, 0, 3, 2, 3, 4]!!
    #   SO THE 4 ROOTS AT P_3 HAVE v_3 = +1, AND THE 4 ROOTS AT P_3bar HAVE v_3 = -1!!
    #   THEREFORE u = 3^{e_val} * u_unit (with u_unit in Z_81^x, log_3(u) = log_3(u_unit) since log_3(3) = 0!!),
    #   AND 3^{e_val} * (u + u^{-1}) = 3^{2*e_val} * u_unit + u_unit^{-1}  IS AN ALGEBRAIC INTEGER IN O_K!!
    half_M = M // 2
    def to_signed(x):
        x %= M
        return x - M if x > half_M else x

    for e_val in e_range:
        p3_2e = (3 ** (2 * e_val)) % M
        s = 3 ** e_val
        for flip in (False, True):
            for z in zetas:
                zu = F.mul(z, u1)
                zu_inv = F.inv(zu)
                if not flip:
                    t = F.add(F.scale(p3_2e, zu), zu_inv)
                else:
                    t = F.add(F.scale(p3_2e, zu_inv), zu)
                # Exact Frobenius conjugates t0, t1, t2, t3 in Q_81 -> P_4(T) = prod_{k=0}^3 (T - t_k) in Z_3[T] mod 3^{B3}!
                t0 = t
                t1 = F.frob(t0)
                t2 = F.frob(t1)
                t3 = F.frob(t2)
                # Elementary symmetric polynomials (must lie in Z_3 = (val, 0, 0, 0) mod 3^{B3}!)
                e1 = F.add(F.add(t0, t1), F.add(t2, t3))
                e2 = F.add(F.add(F.mul(t0, t1), F.mul(t0, t2)), F.add(F.add(F.mul(t0, t3), F.mul(t1, t2)), F.add(F.mul(t1, t3), F.mul(t2, t3))))
                e3 = F.add(F.add(F.mul(F.mul(t0, t1), t2), F.mul(F.mul(t0, t1), t3)), F.add(F.mul(F.mul(t0, t2), t3), F.mul(F.mul(t1, t2), t3)))
                e4 = F.mul(F.mul(t0, t1), F.mul(t2, t3))
                # Sanity: all must be in Z_3 (coords 1,2,3 == 0 mod M)!
                c3 = to_signed(-e1[0])
                c2 = to_signed(e2[0])
                c1 = to_signed(-e3[0])
                c0 = to_signed(e4[0])
                cs = [c0, c1, c2, c3, 1]
                # Bound check: true integer coeffs must be significantly smaller than 3^{B3}/2
                # (for |Y|=1, |T| <= 2*s, so |c3| <= 8*s, |c2| <= 24*s^2, |c1| <= 32*s^3, |c0| <= 16*s^4!)
                if abs(c3) > 8 * s or abs(c2) > 24 * s * s or abs(c1) > 32 * (s**3) or abs(c0) > 16 * (s**4):
                    continue
                if max(abs(x) for x in cs) > max_coeff:
                    continue
                # Expand P_4(s * (Y + Y^{-1})) * Y^4 -> palindromic degree-8 poly P_8(Y)!
                p8 = [0] * 9
                for j in range(5):
                    cj = cs[j] * (s ** j)
                    for m in range(j + 1):
                        p8[4 + j - 2 * m] += cj * math.comb(j, m)
                g = math.gcd(*[abs(x) for x in p8 if x])
                p8 = [x // g for x in p8]
                if p8[-1] < 0: p8 = [-x for x in p8]
                lc = p8[-1]
                while lc % 3 == 0: lc //= 3
                if lc != 1: continue
                rts = np.roots(p8[::-1])
                if float(np.max(np.abs(np.abs(rts) - 1.0))) > 1e-6:
                    continue
                _, facs = flint.fmpz_poly(p8).factor()
                if len(facs) != 1 or facs[0][1] != 1:
                    continue
                p8_t = tuple(p8)
                if p8_t not in seen_polys:
                    seen_polys.add(p8_t)
                    hits.append((p8_t, tuple(cs), e_val))
    return hits


if __name__ == "__main__":
    # Self-test blind Q_81 synthesis on BOTH D=16448 and D=50432!!
    tests = [
        ("D16448", [1, -2, -6, 0, 2], [1, 1, -1, 0], [1, -1, 0, 0],
         (81, -108, 36, 108, -134, 108, 36, -108, 81)),
        ("D50432", [1, 0, -10, -12, -1], [-2, -6, -2, 1], [11, 10, 0, -1],
         (6561, -5832, 2268, 2952, -10874, 2952, 2268, -5832, 6561)),
    ]
    for name, poly, A, B, true_p8 in tests:
        F = Q81Field(poly, 16)
        i_q81 = F.sqrt_m1()
        # u = (A + B*i) / (A - B*i) -> check which sign of i makes v_3(A + B*i) > 0!
        num = F.add(tuple(x % F.MOD for x in A), F.mul(tuple(x % F.MOD for x in B), i_q81))
        den = F.sub(tuple(x % F.MOD for x in A), F.mul(tuple(x % F.MOD for x in B), i_q81))
        if F.v3_elem(num) < F.v3_elem(den):
            i_q81 = F.scale(F.MOD - 1, i_q81)
            num, den = den, num
        v_num = F.v3_elem(num)
        assert F.v3_elem(den) == 0
        # Factor out 3^{v_num} from num to get unit part u_unit = (num / 3^{v_num}) / den!
        num_u = tuple((x // (3 ** v_num)) % F.MOD for x in num)
        u_unit = F.mul(num_u, F.inv(den))
        log_u = F.log3(u_unit)
        print(f"\n[{name}] v_3(pi_3) = {v_num}, log_3(u_GS) mod 3^12 = {tuple(x % (3**12) for x in log_u)}")
        for B3 in (6, 7, 8, 9):
            t0 = time.time()
            hits = blind_synthesize_deg8_cm_q81(poly, tuple(x % (3**B3) for x in log_u), B3)
            found = any(h[0] == true_p8 or h[0] == tuple(h_c * ((-1)**k) for k, h_c in enumerate(true_p8)) for h in hits)
            print(f"  B_3 = {B3} ternary digits ({B3*1.585:.1f} bits): {len(hits)} hit(s), FOUND_TRUE={found} ({time.time()-t0:.2f}s)!")
            for h in hits[:3]:
                print(f"    -> {list(h[0])} (e={h[2]})")
