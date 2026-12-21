"""Verify the finite calculations in the twelve Mordell--Weil descents of Paper 05.

Run with python scripts/verify_paper5_descent.py from python/. The argument
turning the checked local calculations into global bounds is in the paper.
No analytic ranks, L-values or stored audit results are used.
"""
from __future__ import annotations

import sys
from itertools import product
from math import prod
from pathlib import Path

from sympy import I, discriminant, expand, factorint, isprime, rem, resultant, symbols

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from ecdlp_barriers.bianchi_torsion_and_lvalues import (
    Qi, _ec_add_qi, _verify_on_qi, bianchi_curve_specs,
)

X, Y, tau = symbols("X Y tau")
pi = 1 + I


def equation(row, x, y):
    """Original left side minus right side in the coordinates supplied."""
    ring, _, model, _, _ = row
    u = I if ring == "zi" else tau
    a1, a2, a3, a4, a6 = (r + u*s for r, s in model)
    return expand(y**2 + a1*x*y + a3*y - x**3 - a2*x**2 - a4*x - a6)


def reduce_tau(p):
    return rem(expand(p), tau**2 - tau + 2, tau)


def norm(p):
    p = expand(p)
    if p.has(tau):
        return reduce_tau(p*p.subs(tau, 1-tau))
    return expand(p*p.conjugate())


def verify_lower_bounds(rows):
    # The discriminant of the cubic after completing the square is Delta/16.
    for j, point, k, p, num in (
        (6, (Qi(1), Qi(0)), 3, 13, Qi(333, 12)),
        (7, (Qi(0), Qi(0, 2)), 5, 17, Qi(528)),
        (8, (Qi(0), Qi(0)), 3, 29, Qi(-188, -980)),
    ):
        model = tuple(Qi(*a) for a in rows[j][2])
        assert _verify_on_qi(model, point)
        multiple = point
        for _ in range(k - 1):
            multiple = _ec_add_qi(model, multiple, point)
            assert multiple is not None and _verify_on_qi(model, multiple)
        assert multiple[0] == num / Qi(p**2) and multiple[0].denom_lcm() == p**2
        eq = equation(rows[j], X, Y)
        cubic = expand(eq.coeff(Y)**2 / 4 - eq.subs(Y, 0))
        assert isprime(p) and p > 2 and norm(16*discriminant(cubic, X)) % p != 0


def gaussian_pair(z):
    a, b = expand(z).as_real_imag()
    assert a.is_Integer and b.is_Integer
    return int(a), int(b)


def check_image(a, b, excluded):
    """Count surviving square classes from the support of b and two unit charts."""
    def residue(t):
        x, y = gaussian_pair(t)
        return x % 4, y % 4

    squares = {residue((x+I*y)**2) for x, y in product(range(4), repeat=2)}
    assert squares == {(0, 0), (1, 0), (3, 0), (0, 2)}
    # The only Gaussian primes occurring in this table, up to association.
    primes = (pi, 3, 7, 5+4*I, 1-4*I)
    assert all(isprime(norm(q)) or (isprime(q) and q % 4 == 3) for q in primes)

    def signature(t):
        """Bit zero records the unit i. Other bits record prime parities."""
        t = expand(t)
        assert t != 0
        parity = support = 0
        for j, q in enumerate(primes, start=1):
            while all(c.is_Integer for c in expand(t/q).as_real_imag()):
                support |= 1 << j
                parity ^= 1 << j
                t = expand(t/q)
        assert t in (1, -1, I, -I)
        return parity | int(t in (I, -I)), support

    b_class, support = signature(b)
    possible = {k for k in range(1 << (len(primes)+1)) if k & ~(support | 1) == 0}
    for d in excluded:
        d_class, d_support = signature(d)
        assert d_support & ~support == 0 and d_class not in (0, b_class)
        for c, e in ((d, b/d), (b/d, d)):
            for x, y in squares:
                z = x + I*y
                assert residue(c*z**2 + a*z + e) not in squares
        # The image is a subgroup containing [b].
        possible.difference_update((d_class, d_class ^ b_class))
    return len(possible)


def verify_two_isogenies(rows):
    # j, a, b, a', b', excluded classes on the original and the dual.
    for j, a, b, dual_a, dual_b, excluded, dual_excluded in (
        (1, 2, -3, -1, 1, (I,), ()),
        (2, -1+2*I, -1, 2-4*I, 1-4*I, (), (I,)),
        (3, -6+4*I, 5+4*I, 3-2*I, -4*I, (I,), (pi,)),
        (4, 3, 4, -6, -7, (pi, 1-I), (I,)),
        (6, 3+6*I, -8+8*I, -6-12*I, 5+4*I, (), (I,)),
        (7, 5, 8, -10, -7, (), (I,)),
    ):
        if j == 6:
            x = X/pi**2 + 2
            eq = pi**6 * equation(rows[j], x, Y/pi**3 - pi*x/2)
        else:
            eq = equation(rows[j], X + {1: 1, 4: 1, 7: 2}.get(j, 0), Y)
        assert expand(eq - Y**2 + X**3 + a*X**2 + b*X) == 0
        scale = 2 if j in (1, 3) else 1
        assert expand(-2*a - scale**2*dual_a) == 0
        assert expand(a**2 - 4*b - scale**4*dual_b) == 0
        sizes = check_image(a, b, excluded), check_image(dual_a, dual_b, dual_excluded)
        assert sizes == ((4 if j in (6, 7) else 2), 2)


def verify_three_isogenies(rows):
    # x = X+x0, y = Y+mX+y0. The horizontal line at the new origin is a flex.
    for j, x0, y0, m, A, B in (
        (5, -1, 1+I, -1-2*I, -1-4*I, 2+2*I),
        (9, 2, 2, 2, 5, 7),
        (10, 2, 2, 2, 5, 7),
        (11, 1-tau, 2*tau-1, tau-3, 2*tau-5, 3*tau-1),
        (12, 0, 1-tau, -tau, -tau, 2-tau),
    ):
        eq = equation(rows[j], X+x0, Y+m*X+y0)
        assert reduce_tau(eq - Y**2 - A*X*Y - B*Y + X**3) == 0
        gaussian = rows[j][0] == "zi"

        def roots(p):
            return [h for h in range(p) if (h*h + 1 if gaussian else h*h-h+2) % p == 0]

        # A unique prime divides B, even when the underlying rational prime splits.
        b_primes = list(factorint(norm(B)))
        assert len(b_primes) == 1
        p = b_primes[0]
        if len(roots(p)) == 2:
            assert not gaussian and sum(B.subs(tau, h) % p == 0 for h in roots(p)) == 1
        bad = set(factorint(norm(B**3 * (A**3 - 27*B))))
        assert bad == {2, 53 if j == 5 else 7 if j <= 10 else 11}
        for p in bad:
            if p == 7:
                # The origin reduces to the node, with tangents Y and Y+AX.
                assert len(roots(p)) <= 1 and B == 7 and A % p != 0
            else:
                assert roots(p) and p % 3 == 2


def verify_full_descent(row):
    z = symbols("z")
    f = X**3 - 5*X**2 + (4-4*I)*X + 4
    x = X/pi**2
    assert expand(pi**6 * equation(row, x, Y/pi**3-pi*(x+1)/2) - Y**2 + f) == 0
    g = z**3 + (1-2*I)*z**2 - (3+I)*z - 1+I
    theta, beta = 1-I+I*z**2, 1+I*z-z**2
    assert rem(expand(f.subs(X, theta)), g, z) == 0
    assert [expand(resultant(g, h, z)) for h in (z, beta, theta-beta)] == [1-I, 1, pi]
    disc = discriminant(g, z)
    assert disc == 36-20*I and norm(disc) == 2**5 * 53 and isprime(53)
    assert expand(discriminant(f, X) - 32*I*disc) == 0
    # The squared Minkowski bound is below 11^2 even using 31/10 < pi.
    assert (40**3 * 720)**2 * 4**3 * norm(disc) < (31**3 * 6**6 * 11)**2
    for a, b in product(range(3), repeat=2):
        assert any(c % 3 for c in gaussian_pair(g.subs(z, a+b*I)))
    for h in (2, 3):
        assert all(g.subs({I: h, z: a}) % 5 != 0 for a in range(5))
    assert all((a*a+1) % 7 != 0 for a in range(7))
    assert expand(g.subs(I, 1) - z**2*(z+1)).as_poly(z).trunc(2).is_zero
    assert norm(g.subs(z, 0)) == 2
    assert [(theta.subs({I: 1, z: h}) % 2, beta.subs({I: 1, z: h}) % 2)
            for h in range(2)] == [(0, 1), (1, 1)]

    def mod_two(t):
        a = expand(rem(expand(t), g, z))
        return tuple(tuple(c % 2 for c in gaussian_pair(a.coeff(z, k))) for k in range(3))

    assert mod_two(z**3) == mod_two(z**2 + pi*(z+1))
    assert mod_two(z**4) == mod_two(I*z**2 + pi)
    for A, B, C in product(range(2), repeat=3):
        value = mod_two(beta*(A + B*z**2 + C*z**4))
        assert value[1] == (B, (A+B) % 2)
        if value[1] == (0, 0):
            assert A == B == 0 and value == mod_two(C*(pi+z**2))

    # Halving identity, with T the displacement from X and r_j^2 = X-theta_j.
    r, s, t, T = symbols("r s t T")
    line = r*s*t - (r+s+t)*T
    displacement = r*s + r*t + s*t
    assert expand(prod(T+u**2 for u in (r, s, t)) - line**2 - T*(T-displacement)**2) == 0
    # Flipping s and t gives translation by the two-torsion point at X-r^2.
    flipped = displacement.subs({s: -s, t: -t})
    assert expand((r**2+displacement)*(r**2+flipped) - (r**2-s**2)*(r**2-t**2)) == 0


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the exact checks.")
    rows = dict(enumerate(bianchi_curve_specs(), start=1))
    assert [row[0] for row in rows.values()] == ["zi"]*9 + ["o7"]*3
    verify_lower_bounds(rows)
    verify_two_isogenies(rows)
    verify_three_isogenies(rows)
    verify_full_descent(rows[8])
    print("Paper 05 passed all descent checks for E1 through E12.")


if __name__ == "__main__":
    main()
