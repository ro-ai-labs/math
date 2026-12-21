"""Integral products for the Frobenius-invariant norms of Paper 10.

All valuation coordinates use the ordering 1,q,... (then c,cq,... when
needed). The local units here are *unit parts*: the power of p is removed
before multiplication. Only the comparison with the analytic norm involves
the first-order lift.
"""
from __future__ import annotations

from fractions import Fraction
from math import isqrt, prod
from typing import Any

import sympy as sp

from .gross_stark_orbits import _class_order, _octic_905, _product, _smith
from .overconvergent_eisenstein_gs import _check, palindromic_from_trace_poly
from .overconvergent_sczech import QpQuad

Form = tuple[int, int, int]
Local = tuple[int, int]
Genus = tuple[int, int, int, list[int]]


def _hensel(f: sp.Poly, root: int, n: int) -> int:
    """Lift a simple root to modulus 5^n."""
    df = f.diff()
    _check(int(f.eval(root)) % 5 == 0 and int(df.eval(root)) % 5 != 0, "Invalid Hensel seed")
    digits = 1
    while digits < n:
        digits = min(n, 2 * digits)
        modulus = 5**digits
        root = (root - int(f.eval(root)) * pow(int(df.eval(root)), -1, modulus)) % modulus
    _check(int(f.eval(root)) % 5**n == 0, "Hensel lift failed")
    return root


def _quintic_817(K: QpQuad, v: list[int], units: list[Local], eta: Genus):
    """Build ξ and the products σ^i(ξ) σ^(-i)(ξ), i = 1,2.

    At the degree-one prime ξ has valuation one. The other products are
    local units. Compute them directly as quadratic norms, using one
    extra digit for the denominator 10. No fifth-root extraction is used.
    """
    z, x = sp.symbols("z x")
    f = z**5 - z**4 - 6*z**3 + 5*z**2 + 3*z - 1
    T = -3*z**4 + z**3 + 17*z**2 - 7*z - 2
    R = 3*z**4 - z**3 - 27*z**2 + 7*z + 42
    P = [5, -13, -15, 56, -15, -25]
    _check(sp.rem(R**2 - 19*(100 - T**2), f, z) == 0, "Quintic square class failed")
    _check(sp.rem(5**4 * sp.Poly(P, x).eval(T/5), f, z) == 0, "Quintic trace failed")
    _check(v[:5] == [0, 1, 0, 0, 1] and eta[0] == -19 and eta[2] == 1, "Wrong 817 orientation")
    # Modulo 2 the Artin action at q is z -> z^2. The two quadratics
    # are the orbits {σ,σ⁻¹} and {σ²,σ⁻²} above the fixed trace field.
    s1, p1 = z**4-z**3-6*z**2+4*z+3, z**4-z**3-6*z**2+5*z+2
    s2, p2 = -z**4+z**3+6*z**2-5*z-2, z**4-6*z**2-z+2
    pairs = [(s1, p1), (s2, p2)]
    _check(sp.rem((x-z)*prod(x*x-s*x+b for s, b in pairs)-f.subs(z, x), f, z) == 0,
           "Quintic splitting failed")
    for j, (s, b) in enumerate(pairs, 1):
        a = z**(2**j)
        _check(sp.rem(a*a-s*a+b, f, z, modulus=2) == 0, "Wrong quadratic orbit")

    n, m = K.prec + 1, K.M
    z0 = _hensel(sp.Poly(f, z), 4, n)
    d = _hensel(sp.Poly(z**2+19, z), 4, n)  # √−19 ≡ 9 mod 25
    _check(z0 % 25 == 4 and d % 25 == 9, "Wrong 817 prime")
    beta = d * pow(19, -1, 5*m) % (5*m)
    # ξ/5 = 2/(T−βR) by reciprocity.
    u = 2 * pow(int((T-beta*R).subs(z, z0)), -1, m) % m
    Q = palindromic_from_trace_poly(P)
    _check(int(sp.Poly(Q, x).eval(5*u)) % (5*m) == 0 and u % 5 == 2, "817 root failed")
    parts = [u]
    for j, (s, b) in enumerate(pairs, 1):
        sj, bj = int(s.subs(z, z0)), int(b.subs(z, z0))
        # σ acts by -1 on √−19. Reduce before dividing by 10.
        rem = sp.rem(T + (-1)**j*beta*R, z*z - sj*z + bj, z)
        a, b0 = int(rem.coeff(z)), int(rem.subs(z, 0))
        _check(a % 5 == b0 % 5 == 0, "Nonintegral quadratic remainder")
        _check((a//5 % 5, b0//5 % 5) == [(0, 1), (1, 4)][j-1], "Wrong 817 residue")
        a, b0 = a//5, b0//5
        parts.append((a*a*bj + a*b0*sj + b0*b0) * pow(4, -1, m) % m)
    _check([t % 5 for t in parts] == [2, 4, 3], "Wrong symmetric 817 unit parts")
    _check(-eta[1]*parts[1] % m == u*parts[2] % m, "817 genus product failed")

    # w = σ⁻¹(ξ)/σ(ξ), η = −ξ^(1−σ+σ²−σ³+σ⁴). Check divisors, the
    # sign of w, the group-ring identity, and the fifth power locally.
    e = [-2, 4, -1, 3]
    A = sum(c*x**i for i, c in enumerate(e))
    _check(sp.rem((1-x+x**2-x**3+x**4) - (x**4+x)*A - 5, x**5+1, x) == 0,
           "817 fifth-power identity failed")
    _check((units[0][0] % 5, units[0][1] % 5) == (1, 0), "Wrong sign of w at 817")
    _check(K.scale(-eta[1], _product(K, units[:4], e)) == (pow(u, 5, m), 0),
           "817 local fifth power failed")
    return parts, {"trace_polynomial": P, "fifth_power_w_exponents": e, "genus_sign": -1,
                   "z_mod_25": z0 % 25, "sqrt_neg19_mod_25": d % 25}


def _paired_genus(K: QpQuad, genus: list[Genus], polynomials: dict[int, tuple[int, int]]):
    """For 777 and 897, lift h²=εη₁η₂ in H⁺, picking h by its leading residue."""
    eps, field, discs = (-1, -259, [-259, -111]) if K.D == 777 else (1, 69, [-299, -39])
    _check([g[0] for g in genus] == discs, "Wrong genus order")
    # (1+η)^2/η=(2a-b)/a. The radicand in the product has the stated
    # square class, so h lies in H⁺ before any p-adic comparison.
    rad = Fraction(eps, field)
    for d, unit, k, _ in genus:
        a, b = polynomials[d]
        _check(a == 5**k and ((a*unit)**2 + b*unit + 1) % K.M == 0, "Genus lift failed")
        rad *= Fraction(2*a-b, a)
    square = Fraction(isqrt(rad.numerator), isqrt(rad.denominator))
    _check(rad == square**2 and square != 0, "Genus square class failed")
    unit_sq = eps*genus[0][1]*genus[1][1] % K.M
    seed = next(t for t in (1, 2) if (t*t - unit_sq) % 5 == 0)
    x = sp.Symbol("x")
    h = _hensel(sp.Poly(x*x-unit_sq, x), seed, K.prec)
    return h, {"sign": eps, "radicand_square_class": field,
               "square_factor": [square.numerator, square.denominator], "root_unit_mod_5": seed}


def certify_saturation(
    p: int, D: int, prec: int, classes_sorted: list[Form],
    sigma_vals: dict[Form, int], sigma_units_work: dict[Form, Local],
    genus_gens: list[Genus], basis_meta: list[tuple[str, Any]],
    field_class_certs: list[dict[str, Any]], class_rows: list[dict[str, Any]],
    act: dict[Form, tuple[list[Fraction], list[Fraction]]], prec_work: int | None = None,
) -> dict[str, Any]:
    """Verify integral products for the norms, including fixed generator signs.

    At 7, class_rows must contain the character-corrected norm values.
    """
    from .weight_deformed_gross_stark import CERTIFIED_GENUS_UNIT_SPECS

    _check(prec > 0 and (prec_work is None or prec <= prec_work), "Insufficient norm precision")
    order, m = _class_order(D, classes_sorted)
    h = len(order)
    K = QpQuad(p, D, prec)
    idx = {c: j for j, c in enumerate(order)}
    rows = {r["cid"]: r for r in class_rows}
    certs = {tuple(c["form"]): c for c in field_class_certs}
    v = [sigma_vals[c] for c in order]
    units = [K.scale(1, sigma_units_work[c]) for c in order]
    _check(v[h//2:] == [-x for x in v[:h//2]], "Incorrect action of complex conjugation")
    _check(all(K.mul(units[i], units[i+h//2]) == (1, 0) for i in range(h//2)),
           "Infinite-sign inversion failed")

    def translates(values: list[int]) -> list[sp.Matrix]:
        return [sp.Matrix([values[i//m*m + (i+j) % m] for i in range(h)]) for j in range(m)]

    orig = translates(v)
    genus_v = [sp.Matrix([vec[classes_sorted.index(c)] for c in order]) for _, _, _, vec in genus_gens]
    old = []
    for kind, ref in basis_meta:
        if kind == "sigma":
            j = idx[ref]
            old.append((-1)**(j//m)*orig[j % m])
        else:
            _check(kind == "genus", "Unrecognized norm coordinate")
            old.append(genus_v[ref])

    # The symmetric divisor is (2v₀(a/b) + 2v₀(ab))/2. Check both this
    # formula and the previous rational exponents without any local logs.
    v0 = [rows[c]["two_v"] for c in order]
    _check(v0[h//2:] == [-x for x in v0[:h//2]], "Valuation is not odd")
    targets = sp.Matrix([
        [sp.Rational((-1)**(i//m+j//m)*(v0[(j-i) % m]+v0[(j+i) % m]), 2)
         for j in range(h)] for i in range(h)
    ])
    ordered = [certs[tuple(rows[c]["form"])] for c in order]
    old_exps = sp.Matrix([[sp.Rational(a, b) for a, b in c["sol_rational"]] for c in ordered]).T
    _check(sp.Matrix.hstack(*old)*old_exps == targets, "Rational norm divisor mismatch")

    # Each new column is fixed by local Frobenius, so its unit part is scalar.
    names, basis, parts = [], [], []
    witness = {}

    def add(name: str, column: sp.Matrix, u: Local) -> None:
        _check(u[1] % K.M == 0 and u[0] % p != 0, f"Non-scalar unit part at {D}: {name}")
        _check(all(column[i] == column[i//m*m + (-i) % m] for i in range(h)), "Asymmetric divisor")
        names.append(name)
        basis.append(column)
        parts.append(u[0] % K.M)

    if m == 10:
        _check((p, D) == (5, 817), "Unexpected quintic")
        xi, witness = _quintic_817(K, v, units, genus_gens[0])
        cols = translates([1, 0, 0, 0, 0, -1, 0, 0, 0, 0])
        add("xi", cols[0], (xi[0], 0))
        for i in (1, 2):
            add(f"sigma^{i}(xi) sigma^-{i}(xi)", cols[i]+cols[-i], (xi[i], 0))
    elif m == 8:
        if D == 905:
            # Paper 09's octic verifier only uses the two polynomial coordinates.
            artin = {a: (X, Y, None) for a, (X, Y) in act.items()}
            v, units = _octic_905(K, artin, order, v, units)
            _check(v[:4] == [0, 1, 1, 1], "Wrong 905 complement")
            witness = {"seventh_power_w_exponents": [1, 2, 0, -2]}
        cols = translates(v)
        w = "z" if D == 905 else "w"
        add(f"sigma^2({w})", cols[2], units[2])
        add(f"sigma({w}) sigma^3({w})", cols[1]+cols[3], K.mul(units[1], units[3]))
    else:
        if m == 6 or D == 897:
            add("sigma(w)/sigma^-1(w)", orig[1]-orig[m-1], K.mul(units[1], K.inv(units[m-1])))
        else:
            add("sigma(w)", orig[1], units[1])
        if genus_gens:
            d, ug, _, _ = genus_gens[0]
            add(f"eta_{d}", genus_v[0], (ug, 0))
        if D in (777, 897):
            polynomials = {s["d_split"]: (s["a"], s["b"]) for s in CERTIFIED_GENUS_UNIT_SPECS}
            u, witness = _paired_genus(K, genus_gens, polynomials)
            add("h", (genus_v[0]+genus_v[1])/2, (u, 0))

    B = sp.Matrix.hstack(*basis)
    _check(all(x.is_Integer for x in B), "Nonintegral basis divisor")
    _check(B.rank() == B.cols == targets.rank(), "Symmetric rank mismatch")
    exps = B.gauss_jordan_solve(targets)[0]
    _check(all(x.is_Integer for x in exps) and B*exps == targets, "Nonintegral norm exponents")

    # One fixed change of generators per field. The only nonsign scalar
    # is the cube root reducing to 2 at 7 in Q(sqrt(-3)) inside H⁺_321.
    factors = {
        321: [1, 2],
        473: [1, -1],
        777: [-1, 1, -1],
        817: [-1, 1, 1],
        897: [1, 1, -1],
        993: [1, -1],
    }.get(D, [1] * B.cols)
    twists = [pow(a, p**(prec-1), K.M) for a in factors]
    if D == 321:
        _check(p == 7 and (twists[1]**2+twists[1]+1) % K.M == 0, "Wrong cubic correction")
    normalized = [a*b % K.M for a, b in zip(parts, twists, strict=True)]
    comparisons = []
    for j, c in enumerate(order):
        row = rows[c]
        powers = [int(x) for x in exps[:, j]]
        product = prod(pow(u, e, K.M) for u, e in zip(parts, powers, strict=True)) % K.M
        norm = pow(row["nu_full_work"], -1, K.M)
        ratio = norm * pow(product, -1, K.M) % K.M
        torsion = next(d for d in range(1, p) if pow(ratio, d, p) == 1)
        _check(pow(ratio, torsion, K.M) == 1, f"Principal-unit discrepancy at {p}, {D}, {j}")
        corrected = prod(pow(u, e, K.M) for u, e in zip(normalized, powers, strict=True)) % K.M
        _check(corrected == norm, f"Normalized product failed at {p}, {D}, {j}")
        comparisons.append({
            "form": list(row["form"]), "two_v0": v0[j], "exponents": powers,
            "analytic_part_mod_p": norm % p, "algebraic_part_mod_p": product % p,
            "ratio_mod_p": [ratio % p, 0], "torsion_order": torsion,
            "normalized_part_mod_p": corrected % p, "normalized_match": True,
        })
    return {
        "q_order": m, "comparison_precision": prec, "basis": names,
        "basis_valuations": [[int(x) for x in col] for col in basis],
        "basis_parts_mod_p": [[u % p, 0] for u in parts],
        "generator_twists_mod_p": [a % p for a in factors],
        "normalized_basis_parts_mod_p": [u % p for u in normalized],
        "normalized_products_verified": len(comparisons),
        "complementary_rank": B.cols, "basis_smith": _smith(B),
        "target_smith": _smith(targets), "witness": witness, "classes": comparisons,
    }

