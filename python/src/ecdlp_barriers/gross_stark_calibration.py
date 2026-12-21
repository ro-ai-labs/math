"""Determine the sign of the norm comparison in Paper 10 using arithmetic mod 9.

This computation uses the integer masses of Paper 09. It neither iterates a
distribution lift nor reads the high-precision audit.
"""
from __future__ import annotations

from .gross_stark_residues import Matrix, _masses
from .overconvergent_eisenstein_gs import (
    build_gamma0_2p_farey_presentation,
    conj_Wp,
    mat_mul,
    period_gcd,
    phi_dd_ell2,
    zagier_partial_zeta0,
)
from .overconvergent_sczech import QpQuad, fundamental_pell_unit


def _derivative(h: Matrix, h_w: Matrix) -> tuple[list[int], list[int]]:
    """Evaluate t(x) = κ¹(x)(1) mod 9 using just the first moment mod 3."""
    farey = build_gamma0_2p_farey_presentation(3)
    names, generators = farey["gen_names"], farey["gen_mat"]
    mass = {key: phi_dd_ell2(3, x) for key, x in generators.items()}
    moment = {key: sum(b * v for b, v in enumerate(_masses(3, 3, x))) % 3
              for key, x in generators.items()}

    def defect(v: int, m: int, y: Matrix) -> int:
        # log_3(a+cz) = (a²−1)/2 + (c/a)z mod 9 for 3 | c.
        (a, _), (c, _) = y
        return (5 * (a*a - 1) * v + c * pow(a, -1, 9) * m) % 9

    def evaluate(x: Matrix, values: dict[str, int]) -> int:
        v = m = t = 0
        for key in farey["factor_word"](x):
            y = generators[key]
            (a, b), _ = y
            if key.endswith("i"):
                base = key[:-1]
                t_y = -values[base] - defect(mass[base], moment[base], y)
            else:
                t_y = values[key]
            t = (t + t_y + defect(v, m, y)) % 9
            # The linear coefficient d/a of the action is 1 mod 3.
            m = (m + b * pow(a, -1, 3) * v + moment[key]) % 3
            v += mass[key]
        if v != phi_dd_ell2(3, x):
            raise ArithmeticError("Unexpected mass in the Farey decomposition")
        return t

    def update(values: dict[str, int]) -> dict[str, int]:
        result = {}
        for key in names:
            (a, b), (c, d) = generators[key]
            t = 0
            for i in range(3):
                j = (b + i*d) * pow(a, -1, 3) % 3
                y = ((a + i*c, (b + i*d - j*(a + i*c)) // 3), (3*c, d - j*c))
                t += evaluate(y, values)
            result[key] = t % 9
        return result

    values = update(dict.fromkeys(names, 0))
    if update(values) != values:
        raise ArithmeticError("The first derivative update must be fixed mod 9")
    return [values[key] for key in names], [evaluate(x, values) for x in (h, h_w)]


def certify_calibration() -> dict:
    """Compare the two candidate signs on Q = [2,1,−38] at p = 3."""
    p, D, form = 3, 305, (2, 1, -38)
    A, B, C = form
    T, U = fundamental_pell_unit(D)
    gamma = (((T - B*U) // 2, -C*U), (A*U, (T + B*U) // 2))
    h = mat_mul(gamma, gamma)
    if gamma[1][0] % p == 0 or h[1][0] % (2*p):
        raise ArithmeticError("Expected the stabilizer exponent to be two")
    h_w = conj_Wp(p, h)
    field = QpQuad(p, D, 2)
    inv = pow(2*A, -1, 9)
    tau = (-B*inv % 9, inv)
    finite, complementary = _masses(p, 9, h), _masses(p, 3, h_w)
    f = w = (1, 0)
    for b, mass in enumerate(finite):
        f = field.mul(f, field.pow(field.sub((-b, 0), tau), mass))
    for b, mass in enumerate(complementary):
        linear = field.sub((2 + 3*b, 0), field.scale(3*(1 + 2*b), tau))
        w = field.mul(w, field.pow(linear, mass))
    update, derivative = _derivative(h, h_w)
    if sum(derivative) % p:
        raise ArithmeticError("The correction must lie in 3 Z_3")
    # The norm doubles the logarithmic correction, and exp_3(x) = 1+x mod 9.
    norm = field.norm(field.mul(f, w)) * (1 + 2*sum(derivative)) % 9
    analytic = pow(norm, -1, 9)

    z = zagier_partial_zeta0(A, B, C, D)
    z2 = zagier_partial_zeta0(A // 2, B, 2*C, D)
    two_v0 = 24 * 2 * (z2 - 2*z) / period_gcd(p)
    if two_v0 != 8:
        raise ArithmeticError("The even divisor must be (8,0,−8,0)")
    # Paper 09 gives v(σ_q w) = 4. For σ_q w = 81u, the trace polynomial
    # 81t²−281t+239 gives 81σ_q(t) = 281−81t = u⁻¹ mod 9.
    algebraic = pow(281, -2, 9)
    inverse = pow(algebraic, -1, 9)
    if analytic % p != 1 or analytic != algebraic or analytic == inverse:
        raise ArithmeticError("The positive norm sign was not distinguished mod 9")
    return {
        "p": p, "D": D, "form": list(form), "k_p": 2,
        "gamma": [list(row) for row in gamma], "tau_mod_p2": list(tau),
        "finite_masses": finite, "complementary_masses": complementary,
        "finite_product": list(f), "complementary_product": list(w),
        "derivative_seed_update": update, "derivative_masses": derivative,
        "corrected_norm_mod_p2": norm, "two_v0": int(two_v0),
        "analytic_unit_mod_p2": analytic, "algebraic_unit_mod_p2": algebraic,
        "inverse_unit_mod_p2": inverse, "sign": 1,
    }
