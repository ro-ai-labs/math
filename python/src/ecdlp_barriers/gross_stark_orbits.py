"""Orbit lattices and reconstruction of the projected units in Paper 09.

The valuation matrix is integral. Its columns determine global p-units
of archimedean modulus one up to torsion. Only the last comparison with
the Eisenstein integrals is a finite-precision test.
"""
from __future__ import annotations

from fractions import Fraction
from math import lcm, prod
from typing import Any

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

from .overconvergent_sczech import QpQuad, padic_val

Form = tuple[int, int, int]
Local = tuple[int, int]
Artin = tuple[list[Fraction], list[Fraction], tuple[int, int]]


def _check(condition: bool, message: str) -> None:
    if not condition:
        raise ArithmeticError(message)


def _class_order(D: int, forms: list[Form]) -> tuple[list[Form], int]:
    """Order the classes by q^j, followed by c q^j if c is outside <q>."""
    from .overconvergent_eisenstein_gs import _gauss_reduce_cycle_id, compose_indefinite_forms

    def multiply(x: Form, y: Form) -> Form:
        return _gauss_reduce_cycle_id(*compose_indefinite_forms(x, y, D), D)

    identity = _gauss_reduce_cycle_id(1, 1, (1 - D) // 4, D)
    q = _gauss_reduce_cycle_id(2, 1, (1 - D) // 8, D)
    c = _gauss_reduce_cycle_id(-1, 1, (D - 1) // 4, D)
    powers = [identity]
    while len(powers) <= len(forms):
        a = multiply(q, powers[-1])
        if a == identity:
            break
        powers.append(a)
    m = len(powers)
    _check(m in (4, 6, 8, 10) and m <= len(forms), "Unexpected order of the class of 2")
    order = powers if c in powers else powers + [multiply(c, a) for a in powers]
    _check(len(set(order)) == len(order) and sorted(order) == sorted(forms), "Class generators failed")
    h = len(order)
    _check(order[h // 2] == c, "Unexpected complex conjugation")
    for j, a in enumerate(order):
        _check(multiply(c, a) == order[(j + h // 2) % h], "Wrong action of c")
        _check(multiply(q, a) == order[j - j % m + (j + 1) % m], "Wrong action of q")
    return order, m


def _smith(matrix: sp.Matrix) -> list[int]:
    """Nonzero factors in the saturation of the column span."""
    diagonal = smith_normal_form(matrix, domain=sp.ZZ).diagonal()
    return [abs(int(x)) for x in diagonal if x]


def _local_part(K: QpQuad, n: int, w: Local, artin: Artin, valuation: int) -> tuple[Local, int]:
    """Evaluate p^(-valuation) sigma(w) with K.prec relative digits."""
    X, Y, _ = artin
    den = lcm(*(x.denominator for x in X + Y))
    lift = QpQuad(K.p, K.D, n)
    num = (0, 0)
    for x, y in zip(reversed(X), reversed(Y), strict=True):
        num = lift.add(lift.mul(num, w), (int(den * x), int(den * y)))
    vden = padic_val(den, K.p)
    vnum = valuation + vden
    _check(0 <= vnum <= n - K.prec, "Insufficient precision for conjugate unit part")
    power = K.p**vnum
    _check(all(x % power == 0 for x in num), "Incorrect numerator valuation")
    unit = K.scale(pow(den // K.p**vden, -1, K.M), (num[0] // power, num[1] // power))
    _check(K.norm(unit) % K.p != 0, "Conjugate unit part vanished modulo p")
    return unit, n - vnum


def _product(K: QpQuad, units: list[Local], exponents: list[int]) -> Local:
    value = (1, 0)
    for u, e in zip(units, exponents, strict=True):
        value = K.mul(value, K.pow(u, e))
    return value


def _order(K: QpQuad, x: Local) -> int:
    """Check torsion to full precision. Its order is read in the residue field."""
    y = (1, 0)
    for e in range(1, K.p + 2):
        y = K.mul(x, y)
        if y[0] % K.p == 1 and y[1] % K.p == 0:
            _check(y == (1, 0) and (K.p + 1) % e == 0, "Non-torsion discrepancy")
            return e
    raise ArithmeticError("Residue does not have norm one")


def _octic_905(K: QpQuad, act: dict[Form, Artin], classes: list[Form],
               v: list[int], units: list[Local]) -> tuple[list[int], list[Local]]:
    """Certify a seventh root in Q(w) and its full lattice of conjugates.

    z is a root of the complementary octic of Paper 10. The two polynomial
    identities below suffice, without appealing to a second field computation.
    """
    x = sp.Symbol("x")
    f = sp.Poly([243, -144, 546, -257, 745, -257, 546, -144, 243], x, domain=sp.QQ)
    coeff = [-83061, -232731, -118591, -410425, -34240, -416346, 43074, -227691]
    z = sp.Poly([sp.Rational(b, 121875) for b in reversed(coeff)], x, domain=sp.QQ)
    comp = [27, -18, 72, -41, 89, -41, 72, -18, 27]
    residue = sp.Poly(0, x, domain=sp.QQ)
    for a in comp:
        residue = (residue*z + a).rem(f)
    _check(residue.is_zero, "Complementary octic substitution failed")
    X, Y, _ = act[classes[1]]
    X_inv, Y_inv, _ = act[classes[-1]]
    _check(X_inv == X and Y_inv == [-y for y in Y], "Inverse Artin map is inconsistent")
    A = sp.Poly(X[::-1], x, domain=sp.QQ)
    B = sp.Poly(Y[::-1], x, domain=sp.QQ)
    pair = (A**2 - K.D*B**2).rem(f)
    _check((z**7 - pair**2*x).rem(f).is_zero, "Seventh-power identity failed")

    # z^7 = w (q(w) q^(-1)(w))^2. The seventh power map on local
    # units is invertible since the residue field has size 9.
    inverse = pow(7, -1, 8 * 3**(K.prec - 1))
    new_v, new_units = [], []
    for j in range(8):
        i, k = (j - 1) % 8, (j + 1) % 8
        num = v[j] + 2*(v[i] + v[k])
        _check(num % 7 == 0, "Fractional valuation for the complementary unit")
        new_v.append(num // 7)
        seventh = K.mul(units[j], K.pow(K.mul(units[i], units[k]), 2))
        u = K.pow(seventh, inverse)
        _check(K.pow(u, 7) == seventh, "Local seventh root failed")
        new_units.append(u)
    return new_v, new_units


def certify_orbits(
    p: int, D: int, g_p: int, k_p: int, r_deg: int,
    class_rows: list[dict[str, Any]], canon_to_zeta0: dict[Form, Fraction],
    act: dict[Form, Artin], w_hi: Local, val_prec: int,
    cyc_ids: list[Form], class_u: list[Local], prec: int,
) -> dict[str, Any]:
    """Recover every projected divisor, and compare the resulting unit with every integral."""
    classes, m = _class_order(D, cyc_ids)
    h = len(classes)
    vmap = {tuple(row["form"]): row["valuation_w"] for row in class_rows}
    v = [vmap[a] for a in classes]
    _check(v[h // 2:] == [-x for x in v[:h // 2]], "Wrong infinite-sign action on w")
    _check(all(v[-i % m] == -v[i] for i in range(m)), "Wrong Frobenius action on w")

    # q acts by the shift (v_i) -> (v_{i+1}) on each coset of <q>.
    def translate(values: list[int], n: int) -> sp.Matrix:
        return sp.Matrix(h, n, lambda i, j: values[int(i//m*m + (i+j) % m)])

    T = sp.Symbol("T")
    phi = [int(x) for x in sp.Poly(sp.cyclotomic_poly(m, T), T).all_coeffs()[::-1]]
    d = len(phi) - 1
    orbit = translate(v, m)
    _check(orbit[:, :d+1] * sp.Matrix(phi) == sp.zeros(h, 1), "Cyclotomic relation failed")
    smith = _smith(orbit)
    _check(len(smith) == d, "Wrong orbit rank")
    basis = orbit[:, :d]
    _check(_smith(basis) == smith, "First conjugates do not generate the orbit lattice")

    K = QpQuad(p, D, prec)
    parts = [_local_part(K, val_prec, w_hi, act[a], v[i]) for i, a in enumerate(classes)]
    units = [u for u, _ in parts]
    # w^Phi_m(q) has zero finite divisor and archimedean modulus one.
    # Reduction at the chosen prime is injective on the roots of unity.
    eta = _product(K, units[:d+1], phi)
    torsion = _order(K, eta)
    eta_next = _product(K, [units[(i+1) % m] for i in range(d+1)], phi)
    _check(eta_next == K.conj(eta), "Wrong q-action on the cyclotomic relation")

    # Rows are b and columns are a. Inversion of the argument of zeta
    # changes a^(-1)b^(-1) into ab in the reflected term.
    zeta = [canon_to_zeta0[a] for a in classes]
    _check(zeta[h//2:] == [-z for z in zeta[:h//2]], "Zeta values are not odd")
    _check(all(zeta[(-i) % m] == zeta[i] for i in range(m)), "Zeta inversion failed")

    def smoothed(i: int) -> Fraction:
        return zeta[(i-1) % m] - 2*zeta[i % m]

    def entry(i: int, j: int) -> Fraction:
        scale = Fraction(12*k_p, g_p) * (-1)**(i//m + j//m)
        return scale * (smoothed(j-i) - smoothed(j+i))

    projected = sp.Matrix([[entry(i, j) for j in range(h)] for i in range(h)])
    _check(all(x.is_Integer for x in projected), "Nonintegral projected divisor")
    projected_smith = _smith(projected)
    _check(projected_smith == [Fraction(24*k_p, g_p)] * (d//2),
           "Wrong index in the lattice of skew divisors")
    _check(any(projected[:, j] == r_deg*orbit[:, 0] for j in range(h)), "Seed class absent")
    initial = basis.gauss_jordan_solve(projected)[0]
    _check(basis * initial == projected, "Failed to span projected divisors")
    denominators = [lcm(*(int(x.q) for x in initial[:, j])) for j in range(h)]

    original_v = v
    if D == 905:
        v, units = _octic_905(K, act, classes, v, units)
        basis = translate(v, d)
        _check(_smith(basis) == [1]*d, "Complementary orbit does not saturate")
    coords = basis.gauss_jordan_solve(projected)[0]
    _check(all(x.is_Integer for x in coords) and basis*coords == projected,
           "Integral reconstruction failed")

    # The first row is zero. Thus dropping the powers of p from the
    # conjugates preserves every projected product at the chosen prime.
    _check(projected[0, :] == sp.zeros(1, h), "Projected element is not a local unit")
    local = dict(zip(cyc_ids, class_u, strict=True))
    comparisons = []
    for j, a in enumerate(classes):
        powers = [int(e) for e in coords[:, j]]
        product = _product(K, units[:d], powers)
        _check(K.norm(product) == 1, "Projected product is not norm one")
        ratio = K.mul(local[a], K.conj(product))
        # At D=897, q^2(w) differs from w^(-1) by eta, of order six.
        # The first two representatives use q^2(w)^2 and q^2(w)^4.
        correction = (2, -2, 0, 0, -2, 2, 0, 0)[j] if D == 897 else 0
        _check(ratio == K.pow(eta, correction),
               f"Projected integral mismatch at p={p}, D={D}, form={a}")
        comparisons.append({
            "form": list(a),
            "exponents": powers,
            "relation_exponent": correction,
            "original_denominator": denominators[j],
            "torsion_order": _order(K, ratio),
            "torsion_mod_p": [x % p for x in ratio],
        })
    return {
        "q_order": m,
        "valuations": original_v,
        "rank": d,
        "smith": smith,
        "saturation_index": prod(smith),
        "relation_order": torsion,
        "relation_mod_p": [x % p for x in eta],
        "projected_rank": d // 2,
        "projected_smith": projected_smith,
        "basis_unit": "z" if D == 905 else "w",
        "basis_valuations": v,
        "min_relative_precision": min(n for _, n in parts),
        "comparison_precision": prec,
        "classes": comparisons,
    }
