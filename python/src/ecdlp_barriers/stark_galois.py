"""Paper 08. Galois orbits and exact preimages under 1 - Frobenius.

The algebraic calculation only uses the polynomials of the catalogue.
In particular it is independent of the p-adic integrations. The passage
from these certificates to the ranks uses the Galois-module proof in the text.
"""
from __future__ import annotations

from itertools import combinations

from sympy import QQ, Poly, Rational, Symbol, cancel, discriminant, fraction, invert, isprime, rem


# For the monic polynomial t^3-t^2+b*t+c, use R=(X(t),Y(t)*sqrt(e))
# in coordinates (x,2y+1). For X and Y each tuple encodes (at^2+bt+c)/d.
# The final entry is the expected trace (x, (2y+1)/sqrt(e)), or O.
_LIFTS = {
    316: (-4, 2, -79, (22, -11, -94, 1), (-3806, 2024, 16247, 79), (0, -1)),
    321: (-4, 1, -107, (-22, 55, -7, 3), (9592, -25674, 4499, 963),
          (Rational(353, 196), Rational(1573, 1372))),
    469: (-5, 4, -7, (33, -11, -163, 7), (792, -264, -4059, 49), None),
    568: (-6, -2, -2, (7, -12, -36, 2), (34, -41, -192, 2),
          (Rational(-1, 2), Rational(-11, 2))),
}


def _trace_obstruction(D, e, tx, ty):
    """Prove nondivisibility by 3 in the complementary genus field."""
    from .overconvergent_sczech import _ec_order_mod_ell

    ell, root = {316: (97, 42), 321: (29, 3), 568: (67, 20)}[D]
    assert isprime(ell) and ell != 11 and (root**2-e) % ell == 0
    x = int(tx.p)*pow(int(tx.q), -1, ell) % ell
    y = (root*int(ty.p)*pow(int(ty.q), -1, ell)-1)*pow(2, -1, ell) % ell
    assert (y*y+y - (x**3-x*x-10*x-20)) % ell == 0
    order = _ec_order_mod_ell((0, -1, 1, -10, -20), (x, y), ell)
    size = 1+sum((j*j+j - (i**3-i*i-10*i-20)) % ell == 0
                 for i in range(ell) for j in range(ell))
    assert size % 3 == 0 and size % order == 0 and (size//order) % 3 != 0
    return {"prime": ell, "sqrt_e": root, "trace_xy": [x, y],
            "group_size": size, "trace_order": order}


def _verify_lift(D: int, f: list[int]) -> dict:
    from .overconvergent_sczech import find_two_prime_infinite_order_witness

    b, c, e, X, Y, trace = _LIFTS[D]
    t = Symbol("t")
    p = t**3 - t**2 + b*t + c
    assert discriminant(p, t) == D and Poly(p, t, domain=QQ).is_irreducible
    # Inertness, the complementary genus field splitting at 11, and
    # the fixed root of the monogenic cubic determine the reflection.
    assert pow(D, 5, 11) == 10 and pow(e, 5, 11) == 1
    assert len([j for j in range(11) if p.subs(t, j) % 11 == 0]) == 1

    def reduce(expr):
        numerator, denominator = fraction(cancel(expr))
        inverse = invert(denominator, p, t, domain=QQ)
        return rem(numerator * inverse, p, t, domain=QQ)

    def coordinates(coeffs):
        a2, a1, a0, den = coeffs
        value = (a2*t**2 + a1*t + a0)/den
        # The other roots have sum s and product q.
        s = 1-t
        q = b-t*s
        pair_sum = (a2*(s**2-2*q) + a1*s + 2*a0)/den
        quotient = (a2*s+a1)/den
        return value, pair_sum, quotient

    x, sx, ux = coordinates(X)
    y, sy, uy = coordinates(Y)
    assert reduce(4*x**3 - 4*x**2 - 40*x - 79 - e*y**2) == 0

    if D == 316:
        # Darmon–Pozzi–Vonk, Diagonal restrictions of p-adic Eisenstein
        # families, Example 3. Check their primitive x-polynomial directly
        # in the cubic field, with w = sqrt(e)*y in the completed square.
        assert reduce(x**3+95*x**2+64*x-158) == 0
        xx, yy = x, y
        for doubling in (True, True, False, True):
            if doubling:
                slope = reduce((12*xx**2-8*xx-40)/(2*e*yy))
                other = xx
            else:
                slope = reduce((yy-y)/(xx-x))
                other = x
            z = reduce(1-xx-other + e*slope**2/4)
            xx, yy = z, reduce(-yy - slope*(z-xx))
        assert xx.has(t)
        assert reduce(
            72456194397209968278659172637696*xx**3
            - 175475962538109348211894597561280*xx**2
            - 183621530533243510414048237467536*xx
            + 103446014224118434016969398063313
        ) == 0

    # The two chords through R_3 and +/-R_2. First compute x(R_3-R_2).
    delta = (1-t)**2 - 4*(b-t*(1-t))
    xdiff = reduce(1-sx + e*sy**2/(4*ux**2*delta))
    assert xdiff.has(t)
    assert reduce(sum(a*xdiff**(3-i) for i, a in enumerate(f))) == 0
    # Next compute R_3+R_2 and the trace, with y-coordinate divided by sqrt(e).
    m = reduce(uy/ux)
    u = reduce(1-sx + e*m**2/4)
    v = reduce(-sy/2 - m*(u-sx/2))
    if trace is None:
        assert reduce(u-x) == 0 and reduce(v+y) == 0
        witness = None
    else:
        n = reduce((v-y)/(u-x))
        tx = reduce(1-u-x + e*n**2/4)
        ty = reduce(-y - n*(tx-x))
        assert (tx, ty) == trace
        assert 4*tx**3 - 4*tx**2 - 40*tx - 79 == e*ty**2
        witness = find_two_prime_infinite_order_witness(
            (0, -1, 1, -10, -20), [int(tx.q), -int(tx.p)], {2, 7, 11}
        )
        assert witness["infinite_order_proved"]
    return {
        "monic_cubic": [1, -1, b, c],
        "complementary_radicand": e,
        "X": list(X),
        "Y": list(Y),
        "difference_x_coefficients": [str(xdiff.coeff(t, j)) for j in (2, 1, 0)],
        "trace": None if trace is None else list(map(str, trace)),
        "trace_orders": witness,
        "trace_obstruction": None if trace is None else _trace_obstruction(D, e, tx, ty),
        "index_of_differences_and_trace": 3,
    }


def _e14_reductions(f: list[int]) -> list[dict]:
    from .overconvergent_sczech import _ec_order_mod_ell

    out = []
    for ell, root in [(79, 29), (163, 43)]:
        assert (root**2 + 107) % ell == 0
        roots = [x for x in range(ell) if sum(a*x**(3-i) for i, a in enumerate(f)) % ell == 0]
        assert len(roots) == 3
        points = [(x, root*(8560*x*x - 361*x - 7205)*pow(9951, -1, ell) % ell)
                  for x in roots]
        assert all((w*w - (4*x**3+x*x+18*x-23)) % ell == 0 for x, w in points)

        def chord(P, Q):
            x, w = P
            u, v = Q
            assert x != u
            m = (w-v)*pow(x-u, -1, ell) % ell
            z = ((m*m-1)*pow(4, -1, ell)-x-u) % ell
            return z, (-w-m*(z-x)) % ell

        def order(P):
            x, w = P
            y = (w-x-1)*pow(2, -1, ell) % ell
            return _ec_order_mod_ell((1, 0, 1, 4, -6), (x, y), ell)

        trace = chord(chord(*points[:2]), points[2])
        diffs = [order(chord(P, (x, -w))) for P, (x, w) in combinations(points, 2)]
        out.append({"prime": ell, "sqrt_minus107": root, "roots": roots,
                    "trace_order": order(trace), "difference_orders": diffs})
    assert [row["trace_order"] for row in out] == [6, 3]
    assert [row["difference_orders"] for row in out] == [[6, 6, 6], [6, 30, 15]]
    return out


def certify_stark_galois() -> dict:
    """Check cubic lifts, trace and difference orders, and count the orbit dimensions."""
    from .overconvergent_sczech import CERTIFIED_STARK_HEEGNER_CATALOG

    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    x = Symbol("x")
    division = 3*x**4-4*x**3-60*x**2-237*x-21
    assert Poly(division, x, modulus=2).is_irreducible
    rows = CERTIFIED_STARK_HEEGNER_CATALOG
    ranks = {"E_14a1": 0, "E_11a1": 0}
    assert len({(row["curve"], row["D"]) for row in rows}) == len(rows) == 17
    lifts = {}
    reductions = []
    for row in rows:
        curve, D, f = row["curve"], row["D"], row["f"]
        degree = len(f)-1
        assert degree in (1, 2, 3)
        if degree == 3 and curve == "E_11a1":
            lifts[str(D)] = _verify_lift(D, f)
            ranks[curve] += 2
        else:
            if degree == 3:
                assert D == 321 and curve == "E_14a1"
                reductions = _e14_reductions(f)
            ranks[curve] += degree
    assert reductions and set(lifts) == set(map(str, _LIFTS))
    assert ranks == {"E_14a1": 11, "E_11a1": 22}
    with_lifts = ranks.copy()
    with_lifts["E_11a1"] += sum(row["trace"] is not None for row in lifts.values())
    assert with_lifts["E_11a1"] == 25
    return {"orbit_ranks": ranks, "ranks_with_lifts": with_lifts,
            "cubic_lifts": lifts, "E14_321_reductions": reductions}
