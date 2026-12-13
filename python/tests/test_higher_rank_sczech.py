"""Deterministic unit tests for Paper 06 (Universal Infinitesimal-Flag SL_3(O_K) 2-Cocycles)."""
from __future__ import annotations

import mpmath as mp

from ecdlp_barriers.higher_rank_sczech import EllipticSL3Cocycle, column_hnf_upper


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


def test_nonbasechange_gl3_zi_torus_pairing_bilinearity_and_conjugation() -> None:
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


def test_singular_shintani_telescoping_pointwise() -> None:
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
    Ap = {a: eng.mat_pow3(C, a) for a in range(-R, R + 2)}
    Bp = {b: eng.mat_pow3(U2, b) for b in range(-R, R + 2)}
    tot = Z
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            u00 = eng.mat_mul3(Ap[a], Bp[b])
            u10 = eng.mat_mul3(Ap[a + 1], Bp[b])
            u01 = eng.mat_mul3(Ap[a], Bp[b + 1])
            u11 = eng.mat_mul3(Ap[a + 1], Bp[b + 1])
            tot = tot + eng.K_eps(u00, u10, u11, m0) - eng.K_eps(u00, u01, u11, m0)
    prod = tot.to_mp() * det_VL * L_prod
    assert min(abs(prod - 1), abs(prod + 1)) < 5e-3
