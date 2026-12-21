"""Rigorous central-value and derivative enclosures for Paper 05.

Local Tate moves verify the conductor norms. The analytic hypothesis is
the standard entire functional equation with decay in vertical strips for
each completed series. Paper 05 supplies this via the modularity criterion
using the two local witnesses below. Analytic rank is distinct from algebraic rank.
"""
from __future__ import annotations

from collections import Counter
from math import inf, isqrt, prod

from flint import arb, ctx
from sympy import expand, primerange, rem, symbols

from . import bianchi_torsion_and_lvalues as curves
from .bianchi_cup_products import count_ec_trace_o7_general

_TERMS = 2048
_PRECISION = 72
_DERIVATIVE_PRECISION = 224
_SCALE = 10**8


def _dyadic_move(name, u, valuation, pi, model, d):
    """Apply one explicit Tate coordinate change at an additive prime above 2.

    Each entry specifies k,r,s,v for x=π^(2k)X+r, y=π^(3k)Y+sπ^(2k)X+v.
    The second variable u in this routine denotes the integral ring generator.
    """
    moves = {
        "24a1": (1, 0, -u, -2),
        "E_{4+i}": (0, -1, 0, -1),
        "E_{5+4i}^HIT": (1, 1, -1, -2-2*u),
        "56a1": (1, -1, -1, -2*u),
        "E_{5+4i}^MISSED": (0, 0, -1, -1+u),
        "56b1": (1, -2*u, -1, -2-2*u),
        "E_{7+2i}^MISSED": (0, -1, -1, -1-u),
        "E_{1+2t}^(2)": (0, 0, 0, -1),
    }
    k, r, s, v = moves[name.split()[0]]
    a1, a2, a3, a4, a6 = model
    numerators = [
        a1 + 2*s,
        a2 - s*a1 + 3*r - s**2,
        a3 + r*a1 + 2*v,
        a4 - s*a3 + 2*r*a2 - (v+r*s)*a1 + 3*r**2 - 2*s*v,
        a6 + r*a4 + r**2*a2 + r**3 - v*a3 - r*v*a1 - v**2,
    ]
    values = [valuation(z, pi) - k*j for j, z in zip((1, 2, 3, 4, 6), numerators)]
    a, b, c, e, f = values
    minimal = d - 12*k
    if not (0 < minimal < 12 and a >= 1 and b >= 1 and c >= 1 and e >= 1 and f >= 2):
        raise AssertionError("Expected an integral minimal model in additive Tate form")

    # Tate §§7–8. The residue field is F2. For the cubic in step 6 the
    # reduction is X³ + [b=1] X² + [e=2] X + [f=3], in valuation notation.
    if e == 1:  # v(b8) = 2
        symbol, components = "III", 2
    elif c < 2 or e < 2 or f < 3:
        raise AssertionError("Unexpected branch before Tate step 6")
    elif ((b == 1) and (e == 2)) != (f == 3):  # separable cubic
        symbol, components = "I0*", 5
    elif e < 3 or f < 4:
        raise AssertionError("Repeated root must already be translated to zero")
    elif c == 2:  # the first quadratic is separable
        symbol, components = ("I1*", 6) if b == 1 else ("IV*", 7)
    elif b == 1 and e == 3 and f >= 5:
        symbol, components = "I2*", 7
    elif b == 1 and c == 3 and e >= 4 and f >= 6:
        symbol, components = "I3*", 8
    else:
        raise AssertionError("Unexpected Tate branch")
    return symbol, minimal, minimal + 1 - components


def _check_bad_primes(ring, name, coeffs, bad, trace):
    """Check all bad factors by discriminant support, c4 and singular cubic counts."""
    u = symbols("u")
    t, n = (0, 1) if ring == "zi" else (1, 2)
    polynomial = u*u - t*u + n
    a1, a2, a3, a4, a6 = (x + y*u for x, y in coeffs)
    b2, b4, b6 = a1*a1 + 4*a2, a1*a3 + 2*a4, a3*a3 + 4*a6
    b8 = a2*b6 + a1*a1*a6 - a1*a3*a4 - a4*a4
    delta = rem(expand(-b2*b2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6), polynomial, u)
    c4 = rem(expand(b2**2 - 24*b4), polynomial, u)

    def norm(a, b):
        return a*a + t*a*b + n*b*b

    def valuation(z, prime):
        z = rem(expand(z), polynomial, u)
        a, b = int(z.coeff(u, 0)), int(z.coeff(u, 1))
        if not (a or b):
            return inf
        x, y = prime
        q = norm(x, y)
        k = 0
        while True:
            # Divide by x+y*u by multiplying by the conjugate.
            s, r = divmod(a*(x+t*y) + n*b*y, q)
            v, w = divmod(b*x - a*y, q)
            if r or w:
                return k
            a, b = s, v
            k += 1

    support = 1
    local = []
    for pi, ap in bad.items():
        q = norm(*pi)
        d, c = valuation(delta, pi), valuation(c4, pi)
        if not d or d == inf:
            raise AssertionError("Proposed bad prime is outside the discriminant")
        support *= q**d
        if c:
            if q != 2 or ap != 0:
                raise AssertionError("Unexpected additive Euler factor")
            symbol, minimal, exponent = _dyadic_move(name, u, valuation, pi, (a1, a2, a3, a4, a6), d)
        else:
            symbol, minimal, exponent = f"I{d}", d, 1
            # A unit c4 forces minimal multiplicative reduction.
            if q == 2:
                rho = 1 if ring == "zi" or pi == (1, -1) else 0
                A, B, C, D, E = [(a + rho*b) % 2 for a, b in coeffs]
                count = sum((y*y + (A*x+C)*y - x**3 - B*x*x - D*x - E) % 2 == 0
                            for x in range(2) for y in range(2))
                observed = 2 - count
            else:
                observed = trace(pi, pi[1] == 0)
            if abs(observed) != 1 or observed != ap:
                raise AssertionError("Multiplicative Euler factor mismatch")
        local.append({"prime": list(pi), "norm": q, "trace": ap, "kodaira": symbol,
                      "ord_minimal_discriminant": minimal, "conductor_exponent": exponent})
    if norm(int(delta.coeff(u, 0)), int(delta.coeff(u, 1))) != support:
        raise AssertionError("Discriminant has additional prime factors")
    return local


def _modularity_witness(local, primes, bad, trace):
    """Supply the local inputs for Caraiani–Newton, Corollary 6.1.1(2).

    An inertia transvection fixes a unique line over F5. A good Frobenius
    with irreducible polynomial moves it, so its conjugate transvection
    has a different fixed line. Both belong to the cyclotomic kernel.
    """
    witnesses = [p for p in local if p["norm"] % 5
                 and p["norm"] % 2 and p["conductor_exponent"] == 1
                 and p["ord_minimal_discriminant"] % 5]
    if not witnesses:
        raise AssertionError("Missing odd multiplicative prime with transvection on E[5]")
    inertia = witnesses[0]
    for q, pi, inert in primes:
        if q % 5 == 0 or pi in bad:
            continue
        a = trace(pi, inert)
        d = (a*a - 4*q) % 5
        if d in (2, 3):
            return {
                "inertia_prime": inertia["prime"],
                "inertia_ord_minimal_discriminant": inertia["ord_minimal_discriminant"],
                "frobenius_prime": list(pi), "frobenius_norm": q,
                "frobenius_trace": a, "discriminant_mod_5": d,
            }
    raise AssertionError("Missing Frobenius moving the fixed line of the transvection")


def _coefficients(ring, name, coeffs, bad):
    """Multiply reciprocal Euler polynomials in place, keeping integer coefficients."""
    if ring == "zi":
        primes = curves._enumerate_zi_primes(_TERMS)
        discriminant = -4

        def trace(pi, inert):
            if inert:
                return curves._count_ec_trace_zi_inert(coeffs, pi[0])
            return curves._count_ec_trace_zi_split(coeffs, pi)
    elif ring == "o7":
        primes = curves._enumerate_o7_primes(_TERMS)
        discriminant = -7

        def trace(pi, inert):
            if inert:
                return curves._count_ec_trace_o7_inert(coeffs, pi[0])
            return count_ec_trace_o7_general(*coeffs, pi)
    else:
        raise ValueError(ring)
    # Check that all primes through the cutoff are present, including inert ones.
    expected = Counter()
    for p in primerange(2, _TERMS + 1):
        if p == 2:
            expected[2] = 1 if ring == "zi" else 2
        elif discriminant % p == 0:
            expected[p] = 1
        elif pow(discriminant, (p-1)//2, p) == 1:
            expected[p] = 2
        elif p <= isqrt(_TERMS):
            expected[p*p] = 1
    if Counter(q for q, _, _ in primes) != expected or not set(bad) <= {pi for _, pi, _ in primes}:
        raise AssertionError("Incomplete prime list")
    local = _check_bad_primes(ring, name, coeffs, bad, trace)
    c = [0] * (_TERMS + 1)
    c[1] = 1
    for q, pi, inert in primes:
        ap = bad[pi] if pi in bad else trace(pi, inert)
        # New series times 1 - ap X + q X^2 equals the preceding series.
        for m in range(1, _TERMS // q + 1):
            c[m*q] += ap*c[m]
            if pi not in bad and m % q == 0:
                c[m*q] -= q*c[m//q]
    witness = _modularity_witness(local, primes, bad, trace)
    return [(n, a) for n, a in enumerate(c) if a], local, witness


def _tail(c):
    """Bound one sum of (a_n/n) z_n K1(z_n) or (a_n/n) K0(z_n), z_n=c√n."""
    w = c * arb(_TERMS).sqrt()
    if not w > 2:
        raise AssertionError("Tail majorant must be decreasing")
    # |a_n| <= d4(n) √n <= 4n√n and K0(z) <= K1(z) <= 3 exp(-z) for z >= 1.
    # Integrate 12 c x exp(-c sqrt(x)) from the cutoff to infinity.
    return 24 * (w**3 + 3*w**2 + 6*w + 6) * (-w).exp() / c**3


def _series(coefficients, c, order):
    total = arb(0)
    for n, a in coefficients:
        z = c * arb(n).sqrt()
        term = z.bessel_k(order)
        total += a * (z*term if order else term) / n
    return total + arb(0, _tail(c).upper())


def _interval(value):
    """Enclose in a fixed rational grid cell, independent of output formatting."""
    integer = (value * _SCALE).floor().unique_fmpz()
    if integer is None:
        raise AssertionError("Enclosure crosses a grid boundary")
    return [int(integer), int(integer) + 1]


def certify_bianchi_central_bounds() -> list[dict]:
    """Determine the sign and analytic order under the stated analytic hypotheses."""
    results = []
    with ctx.workprec(_PRECISION):
        t = (arb(13)/10).sqrt()
        for ring, name, model, bad, conductor in curves.bianchi_curve_specs():
            coefficients, local, witness = _coefficients(ring, name, model, bad)
            if prod(p["norm"]**p["conductor_exponent"] for p in local) != conductor:
                raise AssertionError("Unexpected conductor norm")
            c = 4*arb.pi() / (arb(4 if ring == "zi" else 7).sqrt() * arb(conductor).sqrt().sqrt())
            at_one = _series(coefficients, c, 1)
            forward = _series(coefficients, c*t, 1)
            backward = _series(coefficients, c/t, 1)
            # The correct sign gives the same central value at t=1 and 13/10.
            gaps = {1: abs(2*at_one - forward - backward), -1: abs(forward - backward)}
            rejected = [sign for sign, gap in gaps.items() if gap > 0]
            if len(rejected) != 1:
                raise AssertionError("Functional equation does not isolate a unique sign")
            sign = -rejected[0]
            order = int(sign < 0)
            value = 2 * at_one
            if order:
                # The K0 expansion can lose many digits to cancellation.
                with ctx.workprec(_DERIVATIVE_PRECISION):
                    scale = 4*arb.pi() / (arb(4 if ring == "zi" else 7).sqrt() * arb(conductor).sqrt().sqrt())
                    value = 4 * _series(coefficients, scale, 0)
            if not value > 0:
                raise AssertionError("Could not establish positivity")
            results.append({
                "name": name,
                "conductor_norm": conductor,
                "local_reduction": local,
                "modularity_witness_mod_5": witness,
                "conditional_sign": sign,
                "conditional_analytic_rank": order,
                "value_or_derivative_numerators": _interval(value),
                "wrong_sign_gap_numerators": _interval(gaps[-sign]),
                "interval_denominator": _SCALE,
                "M_terms": _TERMS,
                "sign_precision_bits": _PRECISION,
                "value_precision_bits": _DERIVATIVE_PRECISION if order else _PRECISION,
            })
    return results
