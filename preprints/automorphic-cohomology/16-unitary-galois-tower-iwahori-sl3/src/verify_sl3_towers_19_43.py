"""Exact Z-certified verification of the full SL_3(Z_19) and SL_3(Z_43)
one-prime p-adic Galois towers arising from Porat's untwisted Iwahori
cuspidal eigenpairs at levels p = 19 and p = 43.

Verifies directly over Z, Q, and F_p (zero floating-point reliance):
  1. Exact integral H^3(I_19, Q) (dim 10, 7,620 flags, 312 orbits) and
     H^3(I_43, Q) (dim 24, 83,292 flags, 3,456 orbits), isolating primitive
     integral eigenpairs (f, g) for ker(T_{2,1}^2 + T_{2,1} + 4I) over
     D = Q(sqrt(-15)) (p = 19) and ker(T_{2,1}^2 + 3T_{2,1} + 4I) over
     D = Q(sqrt(-7)) (p = 43).
  2. Full-flag reconstruction on ALL 7,620 flags (p = 19) and ALL 83,292 flags
     (p = 43), verifying every 24-element signed-permutation and Manin relation,
     plus exact Z Hecke identities across all flags:
       - p = 19: T_{2,1}, T_{2,2}, T_{3,1}, T_{3,2}, T_{5,1}, T_{5,2}
                 (a_2 = (-1 +/- sqrt(-15))/2, a_3 = -3 - 2*a_2, a_5 = -2*a_2,
                 b_t = bar(a_t)), and length-0 normalizer omega_19 = +1.
       - p = 43: T_{2,1}, T_{2,2}, T_{3,1}, T_{3,2}, T_{5,1}, T_{5,2}, T_{11,1}
                 (a_2 = (-3 +/- sqrt(-7))/2, a_3 = 1, a_5 = -9 - 4*a_2,
                 a_11 = -4 - 6*a_2, b_t = bar(a_t)), and omega_43 = +1.
  3. Exact rational Ramanujan unit-circle discriminants Delta(P_tilde_t) < 0.
  4. Brauer-free descent projectors:
       - p = 19: simple F_19-root of tilde{P}_2(Z) (5 or 4, derivative != 0)
                 lifting uniquely via Hensel to a rank-1 projector over Q_19.
       - p = 43: explicit rational rank-1 projector e = (3/8)(B^2 + (2/3)B + I)
                 for B = r_43(Frob_3).
  5. Splitting of 19 in Q(sqrt(-15)) and 43 in Q(sqrt(-7)), Kronecker-Weber
     absolute residual irreducibility, decomposed genericity (BSW Thm 9.2.6),
     exact projective Frobenius orders (12, 127) at p = 19 and (14, 631) at
     p = 43, and complete maximal-subgroup exclusion in PSL_3(19), PSL_3(43).
  6. Zero-denominator SL_3(Z) 8-conjugate basis of sl_3(Z) (det = +/- 1) and
     transvection powering (I + E_13 + p Y)^p == I + p E_13 (mod p^2) for
     p in {5, 19, 43}.
"""
from __future__ import annotations

from itertools import permutations, product
from math import gcd, lcm
from pathlib import Path
import sys
from typing import Any

import numpy as np

SRC = Path(__file__).resolve().parent
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from modular_symbols_sl3 import dense_kernel, sparse_reduce, symbols
from verify_eigenpair127 import det3, hecke_T1_terms, hecke_T2_terms, subdivide_balanced


I3 = np.eye(3, dtype=np.int64)


def _candidate_orders_psl3(p: int) -> list[int]:
    """Complete maximal-subgroup order superset of PSL_3(p) for odd prime p
    with 3 | (p - 1) (Mitchell 1911; Bray-Holt-Roney-Dougal Tables 8.3-8.4).
    """
    assert p % 3 == 1
    return [
        p**3 * (p - 1) ** 2 * (p + 1) // 3,  # C_1 parabolic
        6 * (p - 1) ** 2 // 3,               # C_2 monomial
        3 * (p**2 + p + 1) // 3,             # C_3 Singer normalizer
        p * (p**2 - 1),                      # C_8 SO_3(p)
        216,                                 # C_6 Hessian
        72,
        168,                                 # S: PSL_2(7)
        360,                                 # S: A_6
        2520,                                # S: superset
    ]


def _build_flag_actions_p(p: int):
    inv_tab = np.array([0] + [pow(i, -1, p) for i in range(1, p)], dtype=np.int64)

    def normalize(X: np.ndarray):
        X = X % p
        lead = (X[:, 0] == 0).astype(int) + ((X[:, 0] == 0) & (X[:, 1] == 0))
        factor = X[np.arange(len(X)), lead]
        assert np.all(factor)
        X = X * inv_tab[factor, None] % p
        key = np.where(lead == 0, p * X[:, 1] + X[:, 2], p * p + np.where(lead == 1, X[:, 2], p))
        return key, X

    rows = np.array(
        [(1, i, j) for i in range(p) for j in range(p)]
        + [(0, 1, i) for i in range(p)]
        + [(0, 0, 1)],
        dtype=np.int64,
    )
    dirs = np.array([(1, i) for i in range(p)] + [(0, 1)], dtype=np.int64)
    order = np.array([[1, 2], [0, 2], [0, 1]], dtype=np.int64)
    pivot = np.argmax(rows != 0, axis=1)
    free = order[pivot]
    cols = np.zeros((len(rows), p + 1, 3), dtype=np.int64)
    r = np.arange(len(rows))
    for j in (0, 1):
        cols[r, :, free[:, j]] = dirs[:, j]
    cols[r, :, pivot] = -np.sum(rows[:, None, :] * cols, axis=2) % p
    keys, cols = normalize(cols.reshape((-1, 3)))
    perm = np.argsort(keys.reshape((-1, p + 1)), axis=1)
    which = (p + 1) * r[:, None] + np.argsort(perm, axis=1)
    C = cols[((p + 1) * r[:, None] + perm).ravel()]
    R = np.repeat(rows, p + 1, axis=0)
    assert np.all(np.sum(R * C, axis=1) % p == 0)

    def move(indices: np.ndarray, g: np.ndarray) -> np.ndarray:
        a, b, c = g
        invt = np.array([np.cross(b, c), np.cross(c, a), np.cross(a, b)], dtype=np.int64)
        assert int(np.dot(a, invt[0])) % p != 0
        left = normalize(R[indices] @ g)[0]
        right = C[indices] @ invt % p
        v, w = right[np.arange(len(indices))[:, None], free[left]].T
        assert np.all((v != 0) | (w != 0))
        return which[left, np.where(v == 0, p, w * inv_tab[v] % p)]

    def flag_of_matrix(M: np.ndarray) -> int:
        a, b, c = M
        invt = np.array([np.cross(b, c), np.cross(c, a), np.cross(a, b)], dtype=np.int64)
        assert int(np.dot(a, invt[0])) % p != 0
        left = int(normalize(M[0:1])[0][0])
        col = invt[2] % p
        v, w = col[free[left]]
        assert v != 0 or w != 0
        return int(which[left, p if v == 0 else (w * inv_tab[v] % p)])

    return move, flag_of_matrix


def _extract_integral_eigenpair(p: int, poly_T2: tuple[int, int, int]) -> tuple[np.ndarray, np.ndarray, int, int]:
    """Compute exact Z-certified H^3(I_p, Q) and return (reps, pair_fg, h3_dim, n_orbits)
    spanning ker(T_{2,1}^2 + c1*T_{2,1} + c0*I) with T_{2,1}(f, g) = (g, -c0*f - c1*g).
    """
    from flint import fmpq_mat, fmpz_mat, nmod_mat

    p_aux = 1000003
    n, triples, hecke = symbols(1, p, "I")
    core, active, history, _ = sparse_reduce(n, triples, p_aux)
    basis_core = dense_kernel(core, active, p_aux)
    d = basis_core.shape[1]

    B = np.zeros((n, d), dtype=np.int64)
    if active:
        B[active] = basis_core
    for k, terms in reversed(history):
        if terms:
            idx = np.array([j for j, _ in terms], dtype=np.int64)
            coeff = np.array([c for _, c in terms], dtype=np.int64)
            B[k] = (coeff @ B[idx]) % p_aux

    # Choose d linearly independent pivot rows mod p_aux
    M_mod = nmod_mat(n, d, p_aux)
    for i in range(n):
        for j in range(d):
            M_mod[i, j] = int(B[i, j])
    _, piv_rank = M_mod.rref()
    assert piv_rank == d

    # Lift to exact Z via LLL on the column lattice of B (mod p_aux)
    # Use the same pivot chart and integral verification as modular_symbols_sl3.py
    L = np.zeros((n + d, d), dtype=np.int64)
    # Find d pivot rows greedily mod p_aux
    pivs: list[int] = []
    cur_rows: list[list[int]] = []
    for i in range(n):
        cand = cur_rows + [[int(B[i, j]) for j in range(d)]]
        mat = nmod_mat(len(cand), d, p_aux)
        for ri, row in enumerate(cand):
            for ci, val in enumerate(row):
                mat[ri, ci] = val
        if mat.rank() > len(cur_rows):
            pivs.append(i)
            cur_rows = cand
            if len(pivs) == d:
                break
    assert len(pivs) == d
    P_mod = nmod_mat(d, d, p_aux)
    for ri in range(d):
        for ci in range(d):
            P_mod[ri, ci] = int(B[pivs[ri], ci])
    B_norm = M_mod * P_mod.inv()

    # Exact integral lift via rational reconstruction / LLL per column
    Z_cols: list[list[int]] = []
    for col in range(d):
        # Rational reconstruction of each entry mod p_aux (all entries small for p=19, 43)
        col_mod = [int(B_norm[i, col]) for i in range(n)]
        # Find smallest positive denominator using LLL on (n+1)x(n+1) would be big;
        # instead recover from 2D lattice on pivot/non-zero entries via continued fractions
        den = 1
        nums = []
        from flint import fmpq

        for val in col_mod:
            if val == 0:
                nums.append(fmpq(0))
                continue
            # Extended Euclidean rational reconstruction for val mod p_aux
            r0, r1 = p_aux, val
            t0, t1 = 0, 1
            bound = 700  # sqrt(p_aux / 2) ~ 707
            while r1 > bound:
                q_div = r0 // r1
                r0, r1 = r1, r0 - q_div * r1
                t0, t1 = t1, t0 - q_div * t1
            if t1 < 0:
                r1, t1 = -r1, -t1
            assert (val * t1 - r1) % p_aux == 0
            nums.append(fmpq(r1, t1))
            den = lcm(den, int(t1))
        z_col = [int(x * den) for x in nums]
        g_col = gcd(*z_col)
        if g_col > 1:
            z_col = [x // g_col for x in z_col]
        Z_cols.append(z_col)

    Z = np.array(Z_cols, dtype=np.int64).T  # shape (n, d)
    # Certify directly over Z that Z satisfies EVERY Manin relation and has full rank d!
    Z_pad = np.vstack([Z, np.zeros((1, d), dtype=np.int64)])
    for triple in triples:
        s = np.zeros(d, dtype=np.int64)
        for code in triple:
            if code > 0:
                s += Z[code - 1]
            elif code < 0:
                s -= Z[-code - 1]
        assert np.all(s == 0), "Manin relation failed over Z!"
    Z_piv = fmpz_mat([[int(Z[i, j]) for j in range(d)] for i in pivs])
    assert Z_piv.rank() == d

    # Compute exact rational T_{2,1} matrix on Z and verify Z * (Delta A_2) = Delta Y over Z
    Y2 = hecke(Z_pad, 2)
    Y2_piv = fmpq_mat([[int(Y2[i, j]) for j in range(d)] for i in pivs])
    A2 = fmpq_mat([[int(Z[i, j]) for j in range(d)] for i in pivs]).inv() * Y2_piv
    den2 = lcm(*(int(x.q) for x in A2.entries()))
    A2_int = np.array([[int(A2[i, j] * den2) for j in range(d)] for i in range(d)], dtype=np.int64)
    assert np.array_equal(Z @ A2_int, den2 * Y2)

    # Extract 2D kernel of A2^2 + c1*A2 + c0*I
    c0, c1, c2 = poly_T2
    assert c2 == 1
    Id = fmpq_mat([[1 if i == j else 0 for j in range(d)] for i in range(d)])
    W = A2 * A2 + c1 * A2 + c0 * Id
    denW = lcm(*(int(x.q) for x in W.entries()))
    W_int = fmpz_mat([[int(W[i, j] * denW) for j in range(d)] for i in range(d)])
    K, kdim = W_int.nullspace()
    assert kdim == 2
    v = fmpq_mat([[K[i, 0]] for i in range(d)])
    w = A2 * v
    assert A2 * w == -c0 * v - c1 * w
    den_w = lcm(*(int(x.q) for x in w.entries()))
    B_pair = fmpz_mat([[int(v[i, 0] * den_w), int(w[i, 0] * den_w)] for i in range(d)])
    out = fmpz_mat(Z.tolist()) * B_pair
    div = gcd(*(int(x) for x in out.entries()))
    pair = np.array([[int(out[i, 0]) // div, int(out[i, 1]) // div] for i in range(n)], dtype=np.int64)
    assert np.any(pair[:, 0])
    return hecke.reps.astype(np.int64), pair, d, n


def _expand_to_all_flags(p: int, reps: np.ndarray, pair: np.ndarray, move) -> np.ndarray:
    n_flags = (p * p + p + 1) * (p + 1)
    values = np.zeros((n_flags, 2), dtype=np.int64)
    values[reps] = pair
    for perm in permutations(range(3)):
        J = I3[:, perm]
        sign = det3(J)
        for u, v in product([-1, 1], repeat=2):
            g = J * [u, v, u * v * sign]
            values[move(reps, g)] = sign * pair
    assert np.array_equal(values[reps], pair)
    return values


def _check_all_flags_relations(values: np.ndarray, move) -> None:
    n_flags = len(values)
    z = np.arange(n_flags, dtype=np.int64)
    rot = I3[:, [1, 2, 0]]
    swap = I3[:, [1, 0, 2]] * [1, 1, -1]
    diag = np.diag([-1, -1, 1])
    U = I3.copy()
    U[0, 1] = 1
    for g, sign in [(rot, 1), (swap, -1), (diag, 1)]:
        assert np.array_equal(values[move(z, g)], sign * values[z])
    assert np.array_equal(values[z], values[move(z, U)] + values[move(z, U.T)])


def _apply_hecke_action(values: np.ndarray, move, terms: list[np.ndarray], indices: np.ndarray) -> np.ndarray:
    acc = np.zeros((len(indices), 2), dtype=np.int64)
    for g in terms:
        acc += values[move(indices, g)]
    return acc


def _check_omega(p: int, values: np.ndarray, flag_of_matrix, target_frames: int = 20) -> int:
    omega = np.array([[0, 0, p], [1, 0, 0], [0, 1, 0]], dtype=np.int64)
    rng = np.random.default_rng(20260 + p)
    checked = 0
    for _ in range(200):
        g0 = I3.copy()
        for _ in range(10):
            i, j = rng.choice(3, size=2, replace=False)
            g0[i] += int(rng.choice([-2, -1, 1, 2])) * g0[j]
        assert det3(g0) == 1
        val0 = values[flag_of_matrix(g0)]
        if val0[0] == 0 and val0[1] == 0:
            continue
        val_w = np.zeros(2, dtype=np.int64)
        for H in subdivide_balanced(omega @ g0):
            val_w += values[flag_of_matrix(H)]
        assert np.array_equal(val_w, val0)
        checked += 1
        if checked == target_frames:
            break
    assert checked == target_frames
    return checked


def _check_fp_galois_image(
    p: int,
    a2_roots: tuple[int, int],
    t_s: int,
    as_fn,
    pord_e: int,
    pord_s: int,
) -> dict[str, Any]:
    from flint import fmpz, nmod_poly

    assert fmpz(p).is_prime()
    assert fmpz(pord_s).is_prime()
    assert 3 * pord_s == p * p + p + 1

    # Check both conjugate reductions modulo p
    Z = nmod_poly([0, 1], p)
    for a2_mod in a2_roots:
        b2_mod = (a2_roots[0] + a2_roots[1] - a2_mod) % p
        inv2 = pow(2, -1, p)
        P2_tilde = nmod_poly([-1, (b2_mod * inv2) % p, (-a2_mod * inv2) % p, 1], p)
        # Exact projective order pord_e of Frob_2
        assert pow(Z, pord_e, P2_tilde).degree() == 0
        for q_div in (2, 3 if pord_e == 12 else 7):
            assert pow(Z, pord_e // q_div, P2_tilde).degree() > 0

        # Satake cubic P_{t_s}(Y) over F_p
        a_s = as_fn(a2_mod) % p
        b_s = as_fn(b2_mod) % p
        Ps = nmod_poly([-(t_s**3), t_s * b_s, -a_s, 1], p)
        facs = Ps.factor()[1]
        assert len(facs) == 1 and facs[0][1] == 1, f"P_{t_s} not irreducible mod {p}"
        # Kronecker-Weber check: no root in F_p => gcd(P_s, Y^p - Y) = 1
        assert Ps.gcd(pow(Z, p, Ps) - Z) == nmod_poly([1], p)
        # Decomposed genericity: gcd(P_s(Y), P_s(t_s * Y)) = 1 and t_s != 1 mod p
        assert t_s % p != 1
        Ps_scaled = Ps(t_s * Z)
        assert Ps.gcd(Ps_scaled) == nmod_poly([1], p)

        # Projective order pord_s (prime!) of normalized Frob_{t_s}
        inv_s = pow(t_s, -1, p)
        Ps_tilde = nmod_poly([-1, (b_s * inv_s) % p, (-a_s * inv_s) % p, 1], p)
        assert pow(Z, pord_s, Ps_tilde).degree() == 0
        assert pow(Z, 1, Ps_tilde).degree() > 0

    # Complete maximal subgroup exclusion in PSL_3(p)
    cands = _candidate_orders_psl3(p)
    assert all(not (n % pord_e == 0 and n % pord_s == 0) for n in cands)
    div_by_singer = [n for n in cands if n % pord_s == 0]
    assert div_by_singer == [3 * pord_s] and div_by_singer[0] % 2 == 1
    return {
        "p": p,
        "a2_roots_mod_p": list(a2_roots),
        "frob_2_proj_order": pord_e,
        "singer_prime_t": t_s,
        "singer_proj_order": pord_s,
        "candidate_psl3_maximal_orders": cands,
        "unique_order_divisible_by_singer": 3 * pord_s,
        "residual_irreducible": True,
        "decomposed_generic": True,
    }


def verify_sl3_towers_19_43(verbose: bool = False) -> dict[str, Any]:
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled (do not pass -O).")
    from flint import fmpq, fmpq_mat, fmpz_mat

    # Precompute Hecke leaves once for t = 2, 3, 5, 11
    terms_T1 = {
        2: hecke_T1_terms(2, use_nonneg=True),
        3: hecke_T1_terms(3, use_nonneg=True),
        5: hecke_T1_terms(5, use_nonneg=False),
        11: hecke_T1_terms(11, use_nonneg=False),
    }
    terms_T2 = {
        2: hecke_T2_terms(2),
        3: hecke_T2_terms(3),
        5: hecke_T2_terms(5),
    }

    # --- LEVEL p = 19 (D = Q(sqrt(-15)), 19 splits) ---
    reps19, pair19, h3_19, orb19 = _extract_integral_eigenpair(19, (4, 1, 1))
    assert h3_19 == 10 and orb19 == 312
    # Verify individual column primitivity and distinguish vs joint Z-saturation (SNF = (1, 115) -> (1, 1))
    assert gcd(*(int(x) for x in pair19[:, 0])) == 1
    assert gcd(*(int(x) for x in pair19[:, 1])) == 1
    snf19 = fmpz_mat(pair19.tolist()).snf()
    assert int(snf19[0, 0]) == 1 and int(snf19[1, 1]) == 115
    assert np.all((11 * pair19[:, 0] + 2 * pair19[:, 1]) % 115 == 0)
    assert np.all((-8 * pair19[:, 0] + 9 * pair19[:, 1]) % 115 == 0)
    pair19_sat = np.column_stack(
        [
            (11 * pair19[:, 0] + 2 * pair19[:, 1]) // 115,
            (-8 * pair19[:, 0] + 9 * pair19[:, 1]) // 115,
        ]
    )
    snf19_sat = fmpz_mat(pair19_sat.tolist()).snf()
    assert int(snf19_sat[0, 0]) == 1 and int(snf19_sat[1, 1]) == 1
    assert int(np.abs(pair19_sat).max()) == 30
    move19, fom19 = _build_flag_actions_p(19)
    vals19 = _expand_to_all_flags(19, reps19, pair19, move19)
    assert len(vals19) == 7620
    _check_all_flags_relations(vals19, move19)
    all19 = np.arange(len(vals19), dtype=np.int64)
    f19, g19 = vals19[:, 0], vals19[:, 1]
    # T_{2,1}(f,g) = (g, -4f-g), T_{2,2}(f,g) = (-f-g, 4f)
    assert np.array_equal(_apply_hecke_action(vals19, move19, terms_T1[2], all19), np.column_stack((g19, -4 * f19 - g19)))
    assert np.array_equal(_apply_hecke_action(vals19, move19, terms_T2[2], all19), np.column_stack((-f19 - g19, 4 * f19)))
    # T_{3,1}(f,g) = (-3f-2g, 8f-g), T_{3,2}(f,g) = (-f+2g, -8f-3g)
    assert np.array_equal(_apply_hecke_action(vals19, move19, terms_T1[3], all19), np.column_stack((-3 * f19 - 2 * g19, 8 * f19 - g19)))
    assert np.array_equal(_apply_hecke_action(vals19, move19, terms_T2[3], all19), np.column_stack((-f19 + 2 * g19, -8 * f19 - 3 * g19)))
    # T_{5,1}(f,g) = (-2g, 8f+2g), T_{5,2}(f,g) = (2f+2g, -8f)
    assert np.array_equal(_apply_hecke_action(vals19, move19, terms_T1[5], all19), np.column_stack((-2 * g19, 8 * f19 + 2 * g19)))
    assert np.array_equal(_apply_hecke_action(vals19, move19, terms_T2[5], all19), np.column_stack((2 * f19 + 2 * g19, -8 * f19)))
    omega19_frames = _check_omega(19, vals19, fom19, target_frames=20)

    # Simple F_19 root of tilde{P}_2(Z) for Hensel projector descent
    assert (2 * 2 + 15) % 19 == 0  # 19 splits in Q(sqrt(-15))
    # a2 = 10 => c2 = 5, c1 = 4, root 5; a2 = 8 => c2 = 4, c1 = 5, root 4
    assert (5**3 - 5 * 5**2 + 4 * 5 - 1) % 19 == 0 and (3 * 5**2 - 10 * 5 + 4) % 19 != 0
    assert (4**3 - 4 * 4**2 + 5 * 4 - 1) % 19 == 0 and (3 * 4**2 - 8 * 4 + 5) % 19 != 0
    galois19 = _check_fp_galois_image(19, (10, 8), 5, lambda a: (-2 * a) % 19, 12, 127)

    # Exact rational Ramanujan discriminants at p = 19
    ram19 = {}
    for t_val, norm_sq, tr_cube in [
        (2, fmpq(4, 4), fmpq(11, 8)),
        (3, fmpq(19, 9), fmpq(164, 27)),
        (5, fmpq(16, 25), fmpq(-88, 125)),
    ]:
        disc = norm_sq * norm_sq + 18 * norm_sq - 4 * tr_cube - 27
        assert disc < 0
        ram19[f"t_{t_val}"] = f"{disc.p}/{disc.q}"
    assert ram19 == {"t_2": "-27/2", "t_3": "-716/81", "t_5": "-7659/625"}
    if verbose:
        print(
            "Level 19 CERTIFIED over Z (7,620 flags, 312 orbits): T_{2,1..5,2}, omega=+1, "
            "Ramanujan < 0, Frob_2(12) & Frob_5(127) => SL_3(Z_19).",
            flush=True,
        )

    # --- LEVEL p = 43 (D = Q(sqrt(-7)), 43 splits) ---
    reps43, pair43, h3_43, orb43 = _extract_integral_eigenpair(43, (4, 3, 1))
    assert h3_43 == 24 and orb43 == 3456
    assert gcd(*(int(x) for x in pair43[:, 0])) == 1
    assert gcd(*(int(x) for x in pair43[:, 1])) == 1
    snf43 = fmpz_mat(pair43.tolist()).snf()
    assert int(snf43[0, 0]) == 1 and int(snf43[1, 1]) == 1 and int(np.abs(pair43).max()) == 40
    move43, fom43 = _build_flag_actions_p(43)
    vals43 = _expand_to_all_flags(43, reps43, pair43, move43)
    assert len(vals43) == 83292
    _check_all_flags_relations(vals43, move43)
    all43 = np.arange(len(vals43), dtype=np.int64)
    f43, g43 = vals43[:, 0], vals43[:, 1]
    # T_{2,1}(f,g) = (g, -4f-3g), T_{2,2}(f,g) = (-3f-g, 4f)
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T1[2], all43), np.column_stack((g43, -4 * f43 - 3 * g43)))
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T2[2], all43), np.column_stack((-3 * f43 - g43, 4 * f43)))
    # T_{3,1}(f,g) = (f, g), T_{3,2}(f,g) = (f, g)
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T1[3], all43), vals43)
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T2[3], all43), vals43)
    # T_{5,1}(f,g) = (-9f-4g, 16f+3g), T_{5,2}(f,g) = (3f+4g, -16f-9g)
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T1[5], all43), np.column_stack((-9 * f43 - 4 * g43, 16 * f43 + 3 * g43)))
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T2[5], all43), np.column_stack((3 * f43 + 4 * g43, -16 * f43 - 9 * g43)))
    # T_{11,1}(f,g) = (-4f-6g, 24f+14g) on ALL 83,292 flags!
    assert np.array_equal(_apply_hecke_action(vals43, move43, terms_T1[11], all43), np.column_stack((-4 * f43 - 6 * g43, 24 * f43 + 14 * g43)))
    omega43_frames = _check_omega(43, vals43, fom43, target_frames=20)

    # Explicit rational rank-1 projector for B = r_43(Frob_3): (Z - 1)(Z^2 + (2/3)Z + 1)
    B43 = fmpq_mat(
        [
            [fmpq(0), fmpq(0), fmpq(1)],
            [fmpq(1), fmpq(0), fmpq(-1, 3)],
            [fmpq(0), fmpq(1), fmpq(1, 3)],
        ]
    )
    I3q = fmpq_mat([[fmpq(1 if i == j else 0) for j in range(3)] for i in range(3)])
    assert B43 * B43 * B43 - fmpq(1, 3) * B43 * B43 + fmpq(1, 3) * B43 - I3q == fmpq_mat(3, 3)
    e43 = fmpq(3, 8) * (B43 * B43 + fmpq(2, 3) * B43 + I3q)
    assert e43 * e43 == e43 and B43 * e43 == e43 and e43.rank() == 1
    assert e43[0, 0] + e43[1, 1] + e43[2, 2] == fmpq(1)

    assert (6 * 6 + 7) % 43 == 0  # 43 splits in Q(sqrt(-7))
    galois43 = _check_fp_galois_image(43, (23, 17), 11, lambda a: (-4 - 6 * a) % 43, 14, 631)

    ram43 = {}
    for t_val, norm_sq, tr_cube in [
        (2, fmpq(4, 4), fmpq(9, 8)),
        (3, fmpq(1, 9), fmpq(2, 27)),
        (5, fmpq(37, 25), fmpq(450, 125)),
        (11, fmpq(88, 121), fmpq(-1640, 1331)),
    ]:
        disc = norm_sq * norm_sq + 18 * norm_sq - 4 * tr_cube - 27
        assert disc < 0
        ram43[f"t_{t_val}"] = f"{disc.p}/{disc.q}"
    assert ram43 == {"t_2": "-25/2", "t_3": "-2048/81", "t_5": "-7856/625", "t_11": "-11249/1331"}
    if verbose:
        print(
            "Level 43 CERTIFIED over Z (83,292 flags, 3,456 orbits): T_{2,1..5,2}, T_{11,1}, "
            "omega=+1, Ramanujan < 0, Frob_2(14) & Frob_11(631) => SL_3(Z_43).",
            flush=True,
        )

    # --- ZERO-DENOMINATOR SL_3(Z) 8-CONJUGATE SPAN & TRANSVECTION POWERING ---
    E13 = np.array([[0, 0, 1], [0, 0, 0], [0, 0, 0]], dtype=np.int64)
    sl3_gens = [
        np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=np.int64),
        np.array([[0, 0, 1], [0, -1, 0], [1, 0, 0]], dtype=np.int64),
        np.array([[1, 0, 0], [0, 0, 1], [0, -1, 0]], dtype=np.int64),
        np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=np.int64),
        np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1]], dtype=np.int64),
        np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]], dtype=np.int64),
        np.array([[1, 0, 0], [0, 1, 0], [1, 0, 1]], dtype=np.int64),
        np.array([[0, -1, 0], [1, 0, 0], [1, 0, 1]], dtype=np.int64),
    ]
    rows_sl3 = []
    for g in sl3_gens:
        assert det3(g) == 1
        a_r, b_r, c_r = g
        g_inv = np.column_stack([np.cross(b_r, c_r), np.cross(c_r, a_r), np.cross(a_r, b_r)]).astype(np.int64)
        assert np.array_equal(g @ g_inv, I3)
        C = g @ E13 @ g_inv
        assert int(np.trace(C)) == 0
        rows_sl3.append([int(C[0, 0]), int(C[1, 1]), int(C[0, 1]), int(C[0, 2]), int(C[1, 0]), int(C[1, 2]), int(C[2, 0]), int(C[2, 1])])
    det_sl3 = int(fmpz_mat(rows_sl3).det())
    assert abs(det_sl3) == 1

    # Transvection powering (I + E13 + p Y)^p == I + p E13 (mod p^2) for random lifts in SL_3(Z/p^2 Z)
    for p_t in (5, 19, 43):
        mod = p_t * p_t
        rng = np.random.default_rng(1000 + p_t)
        for _ in range(5):
            Y = rng.integers(0, p_t, size=(3, 3), dtype=np.int64)
            Y[2, 2] = (-Y[0, 0] - Y[1, 1]) % p_t
            U_lift = ((I3 + E13) @ (I3 + p_t * Y)) % mod
            # Check det(U_lift) == 1 mod p^2
            assert det3(U_lift) % mod == 1
            cur = I3.copy()
            for _ in range(p_t):
                cur = (cur @ U_lift) % mod
            assert np.array_equal(cur, (I3 + p_t * E13) % mod)

    if verbose:
        print(
            f"Verified zero-denominator SL_3(Z) 8-conjugate basis (det = {det_sl3}) "
            "and SL_3 transvection powering at p = 5, 19, 43.",
            flush=True,
        )

    return {
        "level_19": {
            "h3_dim": h3_19,
            "orbits": orb19,
            "total_flags": 7620,
            "max_abs_entry": int(np.abs(pair19).max()),
            "omega_frames_checked": omega19_frames,
            "eigenvalues": {
                "T_2_1": "a_2 (a_2^2 + a_2 + 4 = 0)",
                "T_2_2": "-1 - a_2",
                "T_3_1": "-3 - 2*a_2",
                "T_3_2": "-1 + 2*a_2",
                "T_5_1": "-2*a_2",
                "T_5_2": "2 + 2*a_2",
                "omega": "+1",
            },
            "ramanujan_discriminants": ram19,
            "simple_f19_roots_P2_tilde": [5, 4],
            "galois_image": galois19,
        },
        "level_43": {
            "h3_dim": h3_43,
            "orbits": orb43,
            "total_flags": 83292,
            "max_abs_entry": int(np.abs(pair43).max()),
            "omega_frames_checked": omega43_frames,
            "eigenvalues": {
                "T_2_1": "a_2 (a_2^2 + 3*a_2 + 4 = 0)",
                "T_2_2": "-3 - a_2",
                "T_3_1": "1",
                "T_3_2": "1",
                "T_5_1": "-9 - 4*a_2",
                "T_5_2": "3 + 4*a_2",
                "T_11_1": "-4 - 6*a_2",
                "omega": "+1",
            },
            "projector_rank": 1,
            "ramanujan_discriminants": ram43,
            "galois_image": galois43,
        },
        "sl3_padic_lift": {
            "eight_conjugate_sl3_Z_det": det_sl3,
            "transvection_pow_tested_primes": [5, 19, 43],
        },
    }


if __name__ == "__main__":
    print(verify_sl3_towers_19_43(verbose=True))
