"""Verify the four nonzero Paper 06 pairings by arithmetic in Q(i) or Q(omega).

Write h for the tangent slope at the point represented by Omega/pi. The
coordinates X,Y and the completed zeta Z below have been divided by h^2,
h^3 and Omega*h respectively. Every summand of a triangle then has the
same omitted factor (Omega*h)^3. No periods or theta series are evaluated.
"""
from __future__ import annotations

import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from ecdlp_barriers.higher_rank_sczech import EllipticSL3Cocycle, QuadField


def integral(x):
    return x.a.denominator == x.b.denominator == 1


class ExactPairing(EllipticSL3Cocycle):
    """Reuse only the exact matrix and Laurent operations of the flag kernel."""

    def __init__(self, kind, prime):
        self.qf = QuadField(0 if kind == "zi" else -1, 1, None)
        q = self.qf.el
        one, tau = q(1), q(0, 1)
        self.pi = q(*prime)
        self.units = [one, -one, tau, -tau]
        if kind == "zw":
            self.units += [tau*tau, -tau*tau]
        assert self.pi.norm() == len(self.units) + 1
        # 2P = gP. The zeta addition law gives (conj(g)-2)*Z = 1.
        g = self.unit(q(2))
        self.Z = one / (g.conj() - q(2))
        if kind == "zi":
            self.X, self.Y = one, one + tau
            self.h_power = q(1, 2) / q(5)  # h^4
            self.exponent = 4
            a, b = -one / self.h_power, q(0)
        else:
            self.X = one / (q(2) + g)
            self.Y = (one - g) * self.X / q(2)
            self.h_power = q(-4) / (one + q(3)*g) / (self.X*self.X*self.X)  # h^6
            self.exponent = 2
            a, b = q(0), one / self.h_power
        # Curve, tangent and both coordinates of 2P on the scaled equation.
        x, y = self.X, self.Y
        assert y*y == x*x*x + a*x + b
        assert q(2)*y == q(3)*x*x + a
        assert one - q(2)*x == x / (g*g)
        assert -y + x - x/(g*g) == y / (g*g*g)

    def unit(self, numerator):
        # Every nonzero pi-division point has a unique unit representative.
        u, = [v for v in self.units if integral((numerator-v)/self.pi)]
        return u

    def eisenstein(self, numerator, k, shift=0):
        """Return S_k(numerator/pi + shift*H)/(Omega*h)^k."""
        u = self.unit(numerator)
        z, x, y = self.Z, self.X, self.Y
        if shift:
            # H=(0,0) on y^2=x^3-x, fixed by all four units, Z(H)=0.
            assert self.exponent == 4 and shift == 1
            slope = y/x
            z, x = z + slope, slope*slope - x
            y = -slope*x
        q = self.qf.el
        value = -(z, (z*z-x)/q(2), (z*z*z-q(3)*z*x-q(2)*y)/q(6))[k-1]
        for _ in range(k):
            value *= u.conj()
        return value

    def mixed(self, first, second, y):
        """Sum the two-variable term on the preimages of y/pi under L*."""
        a, b = [v.conj() for v in first]
        c, d = [v.conj() for v in second]
        det = a*d - b*c
        assert det.norm() in (1, 2)
        adj = (d*y[0]-c*y[1], a*y[1]-b*y[0])
        r, s = [next(u for u in self.units if integral((v-det*u)/self.pi)) for v in adj]
        kernel = [(0, 0)]
        if det.norm() == 2:
            q = self.qf.el
            delta = q(1, 1)
            kernel = [(l, m) for l, m in product(range(2), repeat=2)
                      if integral((a*q(l)+c*q(m))/delta) and integral((b*q(l)+d*q(m))/delta)]
        assert len(kernel) == det.norm()
        total = sum((self.eisenstein(r, 2, l)*self.eisenstein(s, 1, m)
                     for l, m in kernel), self.qf.ZERO)
        return total / self.qf.el(len(kernel))

    def triangle(self, C, M, CB, v):
        """Evaluate the triangle (I,M,CB) in its unimodular first-column basis."""
        W = [[a[0], b[0], c[0]] for a, b, c in zip(self.I3(), M, CB)]
        det = self.det3(W).conj()
        assert det.norm() == 1
        Wi = self.inv3(W)
        R = [[a.conj() for a in row] for row in self.mat_mul3(self.mat_mul3(Wi, C), W)]
        R2 = self.mat_mul3(R, R)
        zero, one = self.qf.ZERO, self.qf.ONE
        y = [sum((a*b for a, b in zip(row, v)), zero) for row in Wi]
        S = self.eisenstein
        total = det*S(y[0], 1)*S(y[1], 1)*S(y[2], 1)
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            # n_i=0. The coefficient of epsilon in its denominator is
            # D = u*n_j + w*n_k. Each triple below means coeff/(L^2*M).
            D = u, w = R[j][i], R[k][i]
            assert u or w
            J, K = (one, zero), (zero, one)
            terms = [
                (-R[k][j], J, D),
                (-R[j][k], K, D),
                (R[i][i]*u - R2[j][i], D, K),
                (R[i][i]*w - R2[k][i], D, J),
            ]
            lines = [J, K]
            if u and w:
                assert u.norm() == 1 or w.norm() == 1
                lines.append((w, -u))

            def argument(p):
                return p[0].conj()*y[j] + p[1].conj()*y[k]

            for coeff, L, N in terms:
                if not coeff:
                    continue
                if L[0]*N[1] != L[1]*N[0]:
                    total += det*coeff*self.mixed(L, N, (y[j], y[k]))
                # The full pure cubic term vanishes off its dual kernel.
                # Remove all special lines included in the extended term.
                for p in lines:
                    a, b = L[0]*p[0] + L[1]*p[1], N[0]*p[0] + N[1]*p[1]
                    if a and b:
                        total -= det*coeff*S(argument(p), 3)/(a*a*b)
            # Include each coordinate axis once, and any extra line D=0.
            for p in lines[1:]:
                m = [p[0]*Wi[j][r].conj() + p[1]*Wi[k][r].conj() for r in range(3)]
                total += self.K_eps(self.I3(), M, CB, m)*S(argument(p), 3)
        return total

    def pairing(self, c2, c1, a, b, vector):
        z, o = self.qf.ZERO, self.qf.ONE
        C = [[z, z, o], [o, z, -c1], [z, o, -c2]]
        B = [[(a if i == j else z) + b*C[i][j] for j in range(3)] for i in range(3)]
        v = [self.qf.el(n) for n in vector]
        CB = self.mat_mul3(C, B)
        assert self.det3(C) == self.det3(B) == o and CB == self.mat_mul3(B, C)
        for M in (C, B):
            for i, row in enumerate(M):
                assert integral((sum((x*y for x, y in zip(row, v)), z) - v[i])/self.pi)
        return self.triangle(C, C, CB, v) - self.triangle(C, B, CB, v)


def check_vandermonde():
    """Check the cyclic cubic difference by interpolation on a 4 by 4 by 4 grid."""
    def line(a, b, c):
        return a*a*b + a*b*b - (b+c)*(a*a+a*b+b*b) + (b+c)**2*(a+b) - (b+c)**3

    def cyclic(a, b, c):
        return line(a, b, c) + line(b, c, a) + line(c, a, b)

    for a, b, c in product(range(4), repeat=3):
        assert cyclic(a, b, c) - cyclic(b, a, c) == (a-b)*(a-c)*(b-c)


def verify_values():
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    check_vandermonde()
    result = {}
    for name, kind, prime in [
        ("abelian", "zw", (3, 1)),
        ("Eisenstein", "zw", (2, -1)),
        ("Gaussian ramified", "zi", (2, 1)),
        ("Gaussian unramified", "zi", (2, 1)),
    ]:
        calc = ExactPairing(kind, prime)
        q, tau, one = calc.qf.el, calc.qf.TAU, calc.qf.ONE
        if name == "abelian":
            value = calc.pairing(tau, q(-1, 1), tau, tau, (1, -2, 1))
            expected, power = q(-3, -1)/q(14), q(-15, -12)/q(49)
        elif name == "Eisenstein":
            value = calc.pairing(q(0, 2), q(-2, -1), tau*tau*(tau-one), tau*tau, (1, -2, 1))
            expected, power = q(3, 2)/q(7), q(-48, -60)/q(49)
            assert calc.eisenstein(one, 3) == q(-16, -55)/q(686)
        elif name == "Gaussian ramified":
            value = calc.pairing(-tau, one-tau, -one, -tau, (1, 3, 1))
            expected, power = q(4, 2)/q(5), q(16, -32)/q(625)
        else:
            value = calc.pairing(q(1, 3), q(-4, 3), q(-1, 2), one, (1, 1, 1))
            expected, power = q(2, -4), q(16, -32)
            assert calc.eisenstein(one, 3) == q(17, 31)/q(125)
        assert value == expected
        normalized = value*value*calc.h_power
        if calc.exponent == 4:
            normalized = normalized*normalized*calc.h_power
        assert normalized == power
        result[name] = (value, calc.exponent, normalized)
    return result


if __name__ == "__main__":
    for label, (value, k, power) in verify_values().items():
        print(f"{label}  P/(Omega*h)^3 = {value}   (P/Omega^3)^{k} = {power}")
