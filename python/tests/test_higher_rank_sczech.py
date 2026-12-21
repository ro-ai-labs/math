"""Period, field, Fourier and analytic checks for Paper 06."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path

import mpmath as mp
import pytest

from ecdlp_barriers.higher_rank_derivative import certify_e19_derivative
from ecdlp_barriers.higher_rank_fields import certify_characters, certify_fields, norm19_coefficients
from ecdlp_barriers.higher_rank_sczech import EllipticSL3Cocycle, column_hnf_upper

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"


def test_dependent_norm_one_units() -> None:
    # In the irreducible cubic t^3 - t - 1 the second unit is a power of t.
    eng = EllipticSL3Cocycle("zw", dps=22)
    Z, O = eng.qf.ZERO, eng.qf.ONE
    C = [[Z, Z, O], [O, Z, O], [Z, O, Z]]
    U = [[(O if i == j else Z) + C[i][j] for j in range(3)] for i in range(3)]
    assert eng.det3(C) == eng.det3(U) == O
    assert eng.mat_pow3(C, 3) == U


def test_cubic_independence_certificates() -> None:
    # Coefficients in the basis (1, tau), followed by the three reductions
    # in the paper. The final two quadratic characters detect exponent parity.
    examples = [
        ("zw", (0, 1), (-1, 1), (1, 0), (1, 0), (3, 1), (19, 7, 8, 9), (19, 7, 9, 10)),
        ("zw", (0, 2), (-2, -1), (-1, 1), (1, 0), (13, 9), (7, 4, 5, 1), (13, 3, 3, 5)),
        ("zi", (0, -1), (1, -1), (-1, 0), (0, -1), (13, 5), (13, 8, 2, 9), (37, 6, 16, 14)),
        ("zi", (1, 3), (-4, 3), (-1, 2), (1, 0), (13, 5), (5, 2, 3, 1), (29, 12, 4, 27)),
    ]
    for kind, c2, c1, a, b, no_root, first, second in examples:
        eng = EllipticSL3Cocycle(kind, dps=22)
        Z, O = eng.qf.ZERO, eng.qf.ONE
        C = [[Z, Z, O], [O, Z, -eng.qf.el(*c1)], [Z, O, -eng.qf.el(*c2)]]
        U = [[(eng.qf.el(*a) if i == j else Z) + eng.qf.el(*b) * C[i][j]
              for j in range(3)] for i in range(3)]
        assert eng.det3(C) == eng.det3(U) == O
        for reduction, signs in ((no_root, None), (first, (-1, 1)), (second, (1, -1))):
            p, s = reduction[:2]
            assert (s**2 + (s if kind == "zw" else 0) + 1) % p == 0
            c, d, x, y = ((v + s * w) % p for v, w in (c2, c1, a, b))
            roots = {r for r in range(p) if (r**3 + c*r**2 + d*r - 1) % p == 0}
            if signs is None:
                assert not roots
                continue
            r, u = reduction[2:]
            assert r in roots and (x + y*r) % p == u
            assert [pow(t, (p - 1) // 2, p) for t in (r, u)] == [v % p for v in signs]

    # In the infinite subfamilies the discriminant quartic has square leading
    # coefficient. A nonsquare value rules out any repeated quadratic factor.
    for a, expected in ((1, [2, 2, 4, 2, 4]), (3, [4, 0, 2, 1, 4])):
        values = []
        for c in range(5):
            d = a * c - a**2
            disc = c**2 * d**2 - 4 * d**3 + 4 * c**3 - 18 * c * d - 27
            values.append(disc % 5)
            if disc % 5 == 0:
                deriv = 2*c*d**2 + 2*c**2*d*a - 12*d**2*a + 12*c**2 - 18*(d + c*a)
                assert deriv % 5 == 1
        assert values == expected and 2 in values


def test_column_hnf_upper_exact() -> None:
    M = [[2, 4, 0], [0, 3, 6], [1, 2, 5]]
    H = column_hnf_upper(M)
    # Upper triangular with positive diagonal
    for i in range(3):
        assert H[i][i] > 0
        for j in range(i):
            assert H[i][j] == 0
    # Determinant preserved: det(M) = 2*(15-12) - 4*(0-6) = 6 + 24 = 30
    assert H[0][0] * H[1][1] * H[2][2] == 30


def test_sl3_cocycle_and_equivariance_zw_and_zi() -> None:
    for kind in ("zw", "zi"):
        eng = EllipticSL3Cocycle(kind, dps=22)
        Z, O, T = eng.qf.ZERO, eng.qf.ONE, eng.qf.TAU
        E01 = [[O, T, Z], [Z, O, Z], [Z, Z, O]]
        E12 = [[O, Z, Z], [Z, O, O + T], [Z, Z, O]]
        E20 = [[O, Z, Z], [Z, O, Z], [O - T, Z, O]]
        E10 = [[O, Z, Z], [O + T, O, Z], [Z, Z, O]]
        M0 = eng.I3()
        M1 = eng.mat_mul3(E01, E12)
        M2 = eng.mat_mul3(E20, E10)
        M3 = eng.mat_mul3(E12, E20)
        x = [mp.mpc("0.17", "0.23"), mp.mpc("0.41", "0.11"), mp.mpc("0.31", "0.57")]
        coc = (
            eng.psi3(M1, M2, M3, x)
            - eng.psi3(M0, M2, M3, x)
            + eng.psi3(M0, M1, M3, x)
            - eng.psi3(M0, M1, M2, x)
        )
        assert abs(coc) < mp.mpf("1e-18")
        # Fully degenerate col-1-shared triple
        D1 = [[O, T, Z], [Z, O, O], [Z, Z, O]]
        D2 = [[O, O + T, -T], [Z, O, T], [Z, Z, O]]
        deg = (
            eng.psi3(D1, D2, M2, x)
            - eng.psi3(M0, D2, M2, x)
            + eng.psi3(M0, D1, M2, x)
            - eng.psi3(M0, D1, D2, x)
        )
        assert abs(deg) < mp.mpf("1e-18")
        # Equivariance
        g = eng.mat_mul3(E10, E01)
        gx = [sum(g[i][j].to_mp() * x[j] for j in range(3)) for i in range(3)]
        eq = eng.psi3(eng.mat_mul3(g, M0), eng.mat_mul3(g, M1), eng.mat_mul3(g, M2), gx) - eng.psi3(M0, M1, M2, x)
        assert abs(eq) < mp.mpf("1e-18")


def test_gl3_zi_torus_pairing_bilinearity_and_conjugation() -> None:
    eng = EllipticSL3Cocycle("zi", dps=22)
    Z, O = eng.qf.ZERO, eng.qf.ONE
    C = [[Z, Z, O], [O, Z, eng.qf.el(4, -3)], [Z, O, eng.qf.el(-1, -3)]]
    U2 = [[(eng.qf.el(-1, 2) if i == j else Z) + C[i][j] for j in range(3)] for i in range(3)]
    pi5 = eng.qf.el(2, 1)
    x = [(O / pi5).to_mp()] * 3
    P_base = eng.torus_pairing(C, U2, x)
    # Exact closed form: P^4 / Omega^12 == 16(1 - 2i)
    assert abs((P_base**4) / (eng.Omega**12) - mp.mpc(16, -32)) < mp.mpf("1e-17")
    # Signed determinant bilinearity
    P_flip = eng.torus_pairing(C, eng.inv3(U2), x)
    assert abs(P_flip / P_base + 1) < mp.mpf("1e-18")
    # Conjugation invariance under Gamma(2+i)
    X = [[O, pi5, Z], [Z, O, Z], [Z, Z, O]]
    Xi = eng.inv3(X)
    P_conj = eng.torus_pairing(
        eng.mat_mul3(eng.mat_mul3(X, C), Xi),
        eng.mat_mul3(eng.mat_mul3(X, U2), Xi),
        x,
    )
    assert abs(P_conj - P_base) < mp.mpf("1e-17")


def test_singular_shintani_telescoping_pointwise(monkeypatch) -> None:
    monkeypatch.syspath_prepend(str(SCRIPTS))
    from generate_paper6_figure import AXIS, load_shintani_series

    eng = EllipticSL3Cocycle("zw", dps=22)
    Z, O = eng.qf.ZERO, eng.qf.ONE
    C = [[Z, Z, O], [O, Z, eng.qf.el(2, 1)], [Z, O, eng.qf.el(0, -2)]]
    U2 = [[(eng.qf.el(-1, 1) if i == j else Z) + C[i][j] for j in range(3)] for i in range(3)]
    wbar = mp.conj(eng.tau)
    roots = mp.polyroots([mp.mpc(1), 2 * wbar, -2 - wbar, mp.mpc(-1)])
    V_L = mp.matrix([[roots[i] ** j for j in range(3)] for i in range(3)])
    det_VL = mp.det(V_L)
    # Doubly singular covector m0 = (0, 0, 1) where m0.e0 = 0 and m0.Ae0 = 0!
    m0 = [Z, Z, O]
    L_vec = (V_L**-1).T * mp.matrix([0, 0, 1])
    L_prod = L_vec[0] * L_vec[1] * L_vec[2]
    R = 5
    # Check Figure 8's plotted error against the signed sum in both orientations.
    point = load_shintani_series()[AXIS][R - 1]
    assert point["R"] == R
    Ap = {a: eng.mat_pow3(C, a) for a in range(-R, R + 2)}
    Bp = {b: eng.mat_pow3(U2, b) for b in range(-R, R + 2)}
    # Swapping the units reverses the orientation and leaves the power basis fixed.
    mu = [-1 + wbar + r for r in roots]
    for A, B, lam, nu in ((Ap, Bp, roots, mu), (Bp, Ap, mu, roots)):
        regulator = mp.matrix([[mp.log(abs(lam[i])), mp.log(abs(nu[i]))] for i in range(2)])
        tot = Z
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                u00 = eng.mat_mul3(A[a], B[b])
                u10 = eng.mat_mul3(A[a + 1], B[b])
                u01 = eng.mat_mul3(A[a], B[b + 1])
                u11 = eng.mat_mul3(A[a + 1], B[b + 1])
                tot = tot + eng.K_eps(u00, u10, u11, m0) - eng.K_eps(u00, u01, u11, m0)
        prod = tot.to_mp() * det_VL * L_prod
        error = abs(prod - mp.sign(mp.det(regulator)))
        assert error < 5e-3
        assert float(error) == pytest.approx(point["error"], rel=1e-12)


def test_vandermonde_and_exact_periods(monkeypatch) -> None:
    monkeypatch.syspath_prepend(str(SCRIPTS))
    from verify_paper6_alternation import verify_alternation
    from verify_paper6_values import verify_values

    # Verify both projective test matrices exactly. A unit i to the
    # power -3 is i, while every cube root of unity to that power is 1.
    for q, size, character in (
        (5, 31, [0, 1, -1j, 1j, -1]),
        (7, 57, [0, 1, 1, -1, 1, -1, -1]),
    ):
        vectors = [(1, a, b) for a in range(q) for b in range(q)]
        vectors += [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
        assert len(vectors) == size
        matrix = [[character[sum(i*j for i, j in zip(row, col)) % q]
                   for col in vectors] for row in vectors]
        for i, row in enumerate(matrix):
            for j, other in enumerate(matrix):
                assert sum(a*b.conjugate() for a, b in zip(row, other)) == q*q*(i == j)

    checks = verify_alternation()
    assert [v["axis_average"] for v in checks.values()] == [750, -126562500000]
    assert sum(v["constant_terms_checked"] for v in checks.values()) == 1236
    values = verify_values()
    assert [k for _, k, _ in values.values()] == [2, 2, 4, 4]
    assert all(value and power for value, _, power in values.values())


def test_norm19_exact_cancellation(monkeypatch) -> None:
    monkeypatch.syspath_prepend(str(SCRIPTS))
    from verify_paper6_zero import (
        check_fourier_arguments, check_laurent_table, check_planes, check_torsion_sum,
    )

    check_planes()
    check_laurent_table()
    check_fourier_arguments()
    rows = check_torsion_sum()
    assert len(rows) == 3 and all(any(row) for row in rows)
    assert list(map(sum, zip(*rows))) == [0] * 6


def test_degree_six_fields_and_simple_zero() -> None:
    fields = certify_fields()
    assert [f["norm_discriminant"] for f in fields] == [784, 3577, 1025, 20961]
    assert [f["principal_ideals_through_bound"] for f in fields] == [2, 6, 4, 16]
    assert [f["units_in_box"] for f in fields] == [6, 6, 4, 4]
    chars = certify_characters(fields)
    assert [row["absolute_conductor"] for row in chars] == [
        148176, 676053, 328000, 6707520, 1835001,
    ]
    assert [row["unit_index"] for row in chars] == [6, 6, 4, 4, 18]
    with pytest.raises(ValueError):
        certify_e19_derivative([[0, 0], [1, 0]])
    coeffs = norm19_coefficients()
    digest = sha256(json.dumps(coeffs, separators=(",", ":")).encode()).hexdigest()
    assert digest == "3c4ba18ffd89bd7eaa872154c5cc31310fe445df791505736e437693973c0e22"
    result = certify_e19_derivative(coeffs)
    assert result["analytic_rank"] == 1
    assert result["interval_denominator"] == 10**6
    assert result["abs_derivative_numerators"] == [1162969, 1162981]
    # Check the independent exact root number from Poisson summation.
    with mp.workdps(40):
        W = (-1551 - 600*mp.expjpi(mp.mpf(2)/3)) / mp.sqrt(1835001)
        for key in ("real", "imag"):
            a, b = result["root_number_numerators"][key]
            assert a < 10**6 * getattr(W, key) < b
