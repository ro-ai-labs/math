"""Short checks for the real multiplication comparison in Paper 09.

No moment lifting, logarithm, root search or precision guard enters the
finite products. Only the Rademacher homomorphism on ball stabilizers
and arithmetic in (Z/p^2)[sqrt(D)] are needed.
"""
from __future__ import annotations

from math import gcd, isqrt

from .overconvergent_sczech import QpQuad, fundamental_pell_unit

Form = tuple[int, int, int]
Matrix = tuple[tuple[int, int], tuple[int, int]]


def reduced_cycles(D: int) -> dict[Form, int]:
    """Enumerate all reduced forms before taking any class representatives."""
    s = isqrt(D)
    if D % 8 != 1 or s * s == D:
        raise ValueError("Expected a nonsquare discriminant congruent to 1 mod 8")
    forms = set()
    for b in range(1, s + 1):
        for a in range((s - b) // 2 + 1, (s + b) // 2 + 1):
            c, rem = divmod(b * b - D, 4 * a)
            if not rem and gcd(a, b, c) == 1:
                forms.update(((a, b, c), (-a, b, -c)))

    cycles = {}
    while forms:
        start = min(forms)
        current = start
        length = 0
        while True:
            if current not in forms:
                raise ArithmeticError("Reduced forms did not partition into proper cycles")
            forms.remove(current)
            a, b, c = current
            k = ((s + b) // (2 * abs(c))) * (1 if c > 0 else -1)
            current = (c, -b + 2*c*k, a - b*k + c*k*k)
            length += 1
            if current == start:
                break
        cycles[start] = length
    return cycles


def _masses(p: int, power: int, h: Matrix) -> list[int]:
    """Mass at -b mod power, solving for the source a instead of the target b."""
    from .overconvergent_eisenstein_gs import phi_dd_ell2

    (A, B), (C, D) = h
    if C % (2*p) or A*D - B*C != 1:
        raise ValueError("Expected a matrix of Gamma_0(2p)")
    masses = []
    for b in range(power):
        a = (b*A - B) * pow(D - b*C, -1, power) % power
        top_right, rem = divmod(B + a*D - b*(A + a*C), power)
        if rem:
            raise ArithmeticError("Ball transport failed")
        delta = ((A + a*C, top_right), (power*C, D - b*C))
        masses.append(phi_dd_ell2(p, delta))
    if sum(masses) != phi_dd_ell2(p, h):
        raise ArithmeticError("Ball masses do not add up")
    return masses


def direct_ratio(p: int, D: int, form: Form, gamma: Matrix) -> tuple[int, int]:
    """Direct product on p² + p balls, correct modulo p²."""
    from .overconvergent_eisenstein_gs import conj_Wp

    A, B, C = form
    if B*B - 4*A*C != D or A % 2 or B % 4 != 1 or A % p == 0:
        raise ValueError("Expected a form with the chosen orientation")
    field = QpQuad(p, D, 2)
    m = p*p
    inv = pow(2*A, -1, m)
    tau = (-B*inv % m, inv)
    result = (1, 0)
    for n, h in ((m, gamma), (p, conj_Wp(p, gamma))):
        for b, mass in enumerate(_masses(p, n, h)):
            if not mass:
                continue
            if n == m:
                f = ((b + tau[0]) % m, tau[1])
            else:
                f = field.sub(((p+1)//2 + p*b, 0), field.scale(p*(1+2*b), tau))
            unit = field.mul(f, field.inv(field.conj(f)))
            result = field.mul(result, field.pow(unit, mass))
    return result


def check_class_products(p: int, D: int, cycles: list[Form], forms, powers, kp, ratios) -> dict:
    """Check all classes, including the three sign calibrations at D=377."""
    from .overconvergent_eisenstein_gs import mat_mul

    lengths = reduced_cycles(D)
    if sorted(cycles) != sorted(lengths):
        raise ArithmeticError("Reduced cycles and oriented forms disagree")
    T, U = fundamental_pell_unit(D)
    x, y = T, U
    k = 1
    while y % p:
        x, y = (T*x + D*U*y)//2, (T*y + U*x)//2
        k += 1
        if k > p + 1:
            raise ArithmeticError("Pell class order exceeds p+1")
    if (p+1) % (2*k):
        raise ArithmeticError("The Pell unit has norm one in the residue field")
    values = []
    for (form, gamma), h, exponent, ratio in zip(forms, powers, kp, ratios, strict=True):
        expected = gamma
        for _ in range(k - 1):
            expected = mat_mul(expected, gamma)
        if exponent != k or expected != h:
            raise ArithmeticError("Unexpected stabilizer power")
        residue = direct_ratio(p, D, form, h)
        if residue != tuple(t % (p*p) for t in ratio):
            raise ArithmeticError(f"Direct comparison failed at {p}, {D}, {form}")
        values.append(list(residue))
    if D == 377:
        idx = [f for f, _ in forms].index((-256, 117, -13))
        if values[idx] != {3: [1, 6], 5: [1, 15], 7: [1, 14]}[p]:
            raise ArithmeticError("Sign calibration failed")
    return {"cycle_lengths": sorted(lengths.values()), "stabilizer_exponent": k,
            "forms": [list(f) for f, _ in forms], "ratios_mod_p2": values}
