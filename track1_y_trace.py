"""Certify toy CM y-cross-traces by complex balls and independent modular arithmetic.

Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B track1_y_trace.py
from this directory. Writes JSON to standard output. All multipliers are public
test indices. The height is the usual complex modulus in the specified embedding.
"""

import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / ".pylibs"))
from flint import acb, arb, ctx
import sympy as sp

from blueprint_obj1_cm_comparison_microscope import (
    canonical_padic_deuring_lift,
    complete_add_mod_M,
    find_frobenius_eisenstein,
)
from elliptic_unit_trace_blind_recovery import hensel_lift_omega


def toy_group(p):
    assert sp.isprime(p) and p % 12 == 7 and pow(7, (p - 1) // 2, p) == p - 1
    squares = {y * y % p: y for y in range((p + 1) // 2)}
    n = 1
    generator = None
    for x in range(p):
        y = squares.get((x**3 + 7) % p)
        if y is not None:
            n += 1 if y == 0 else 2
            if generator is None:
                generator = (x, y)
    assert n != p and sp.isprime(n) and n > 3
    return n, generator


def modular_coordinates(p, n, generator):
    """Direct modular y and x for all multiples, indexed by a known test label."""
    modulus = p**3
    g = (*canonical_padic_deuring_lift(*generator, p, n, prec=3), 1)
    cur = (0, 1, 0)
    xs, ys = [None], [None]
    for _ in range(1, n):
        cur = complete_add_mod_M(cur, g, modulus)
        inv_z = pow(cur[2], -1, modulus)
        xs.append(cur[0] * inv_z % modulus)
        ys.append(cur[1] * inv_z % modulus)
    assert complete_add_mod_M(cur, g, modulus)[2] == 0
    return xs, ys


def interval_coordinates(n, a, b, w):
    """On C/(Z+wZ), both coordinate lists are accurate up to constant factors.

    With t=1/3, the addition theorem gives
    (wp(z-t)-wp(z+t))*(wp(z)-wp(t))^2 = wp'(z)*wp'(t).
    wp'(t) is nonzero as t is a nonidentity 3-torsion point.
    """
    t = acb(1) / 3
    xt = t.elliptic_p(w)
    inv_alpha = 1 / (a - 1 + b * w)
    xs, ys = [None], [None]
    for m in range(1, n):
        z = m * inv_alpha
        x = z.elliptic_p(w)
        y = ((z - t).elliptic_p(w) - (z + t).elliptic_p(w)) * (x - xt)**2
        xs.append(x)
        ys.append(y)
    return xs, ys


def eisenstein_coordinates(ball, w):
    """Integrality must be proved separately. Certify the unique possible pair."""
    vb = ball.imag / w.imag
    ub = ball.real + vb / 2
    u, v = ub.unique_fmpz(), vb.unique_fmpz()
    assert u is not None and v is not None
    return int(u), int(v)


def trace_checks(values, local_values, keys, w, p, n, beta, lam, weight):
    """Check all requested labels in three different residue/coordinate systems."""
    h = (n - 1) // 2
    inv = [1 / a for a in values[1:h + 1]]
    modulus = p**3
    local_inv = [pow(a, -1, modulus) for a in local_values[1:h + 1]]
    traces = {}
    for k in keys:
        ball = sum((values[k * m % n] * b for m, b in enumerate(inv, 1)), acb(0))
        u, v = eisenstein_coordinates(ball, w)
        assert u % 3 == v % 3 == 0
        local_trace = sum(local_values[k * m % n] * b for m, b in enumerate(local_inv, 1))
        assert (u + v * beta - local_trace) % modulus == 0
        assert (2 * pow(k, weight, n) * (u + v * lam) + 1) % n == 0
        traces[k] = (u, v)
    return traces


def norm(z):
    u, v = z
    return u*u - u*v + v*v


def product(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c - b*d


def check_doubling_formulas(alpha, n, x_trace, y_trace):
    """Compare with the closed forms from summing poles on the three half-periods."""
    roots_mod_two = {(1, 0): (1, 0), (0, 1): (0, 1), (1, 1): (-1, -1)}
    delta = roots_mod_two[tuple(c % 2 for c in alpha)]
    u, v = product(product(alpha, alpha), delta)
    assert (3*u - 2*n - 1, 3*v) == tuple(8*c for c in x_trace)
    assert product((u - 1, v), (u - 1, v)) == tuple(-16*c for c in y_trace)


def check_x_tripling(alpha, x_trace):
    """Uniformization gives 18*X_3=A^3+6*A^2-6*A-1 for A=alpha/unit."""
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    u, v = next((c, d) for c, d in units
                if (c - alpha[0]) % 3 == (d - alpha[1]) % 3 == 0)
    a = product(alpha, (u - v, -v))
    a2 = product(a, a)
    a3 = product(a, a2)
    polynomial = tuple(i + 6*j - 6*k - l for i, j, k, l in zip(a3, a2, a, (1, 0)))
    assert polynomial == tuple(18*c for c in x_trace)


def strictly_nearest(z, pi):
    """Test unique shortest in the known coset z + 3*pi*Z[w]."""
    a, b = pi
    u, v = z
    # Three opposite pairs of Voronoi-relevant shifts.
    for x, y in ((a, b), (-b, a - b), (b - a, -a)):
        dot2 = 2*u*x - u*y - v*x + 2*v*y
        if abs(dot2) >= 3 * norm(pi):
            return False
    return True


def probe(p):
    n, generator = toy_group(p)
    h = (n - 1) // 2
    a, b = find_frobenius_eisenstein(p, n)[0]
    # Match the tangent action of Frobenius to 0 at the chosen prime over p.
    beta = hensel_lift_omega(-a * pow(b, -1, p) % p, p, 3)
    lam = (1 - a) * pow(b, -1, n) % n
    assert pow(lam, 3, n) == 1 and lam != 1
    w = acb(-arb(1) / 2, arb(3).sqrt() / 2)
    xs, ys = interval_coordinates(n, a, b, w)
    xp, yp = modular_coordinates(p, n, generator)
    # An even, CM-weight-one, independently evaluated positive control.
    xkeys = {1, 2, 3, n - 2, lam}
    xtrace = trace_checks(xs, xp, xkeys, w, p, n, beta, lam, 2)
    assert xtrace[1] == (h, 0) and xtrace[2] == xtrace[n - 2] and xtrace[lam] == (0, h)
    yt = trace_checks(ys, yp, range(1, n), w, p, n, beta, lam, 3)
    check_doubling_formulas((a - 1, b), n, xtrace[2], yt[2])
    check_x_tripling((a - 1, b), xtrace[3])
    assert yt[1] == (h, 0)
    for k, (u, v) in yt.items():
        assert yt[n - k] == (-u, -v) and yt[lam * k % n] == (u, v)
    classes = len(set(yt.values()))
    assert classes == (n - 1) // 3
    nonunits = [k for k in yt if pow(k, 6, n) != 1]
    largest = max(nonunits, key=lambda k: norm(yt[k]))
    pi = (1, 0)
    lift_counts = {}
    for j in (1, 2, 3):
        pi = product(pi, (a, b))
        lift_counts[str(j)] = sum(strictly_nearest(z, pi) for z in yt.values())
    rms = math.sqrt(sum(norm(yt[k]) for k in nonunits) / len(nonunits))
    return {
        "p": p, "n": n, "pi": [a, b], "lambda": lam,
        "all_signed_indices_checked": len(yt),
        "x_control_indices": sorted(xkeys), "distinct_y_traces": classes,
        "known_multiple_k2_trace": yt[2], "doubling_formulas_pass": True,
        "known_multiple_k3_x_trace": xtrace[3], "x_tripling_formula_pass": True,
        "non_automorphism_indices": len(nonunits),
        "rms_abs_y_excluding_six_units": rms,
        "max_nonunit_example": {"k": largest, "trace": yt[largest], "norm": norm(yt[largest])},
        "strictly_nearest_in_3_eisenstein_lattice_by_precision": lift_counts,
    }


if __name__ == "__main__":
    ctx.prec = 192
    ctx.threads = 1
    primes = (43, 67, 79, 163, 211, 823, 907, 967, 991, 1051)
    print(json.dumps({"precision_bits": ctx.prec, "curves": [probe(p) for p in primes]}, indent=2))
