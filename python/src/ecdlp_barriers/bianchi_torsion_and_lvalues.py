"""Integral cup filtrations, local symmetries and Hecke actions for Paper 05.

All cohomology and point calculations are exact. Numerical central values
are diagnostics. Conditional rigorous enclosures are in bianchi_central_bounds.
"""
from __future__ import annotations

from collections import Counter, deque
from fractions import Fraction
import itertools
import math
from typing import Any

import numpy as np
from scipy.special import kn

from ecdlp_barriers import bianchi_cup_products as bcp


# ==============================================================================
# 1. Exact Finite-Field Linear Algebra & Division-Free Berkowitz Charpoly
# ==============================================================================

def _gcd_list(lst: list[int]) -> int:
    g = 0
    for x in lst:
        g = math.gcd(g, abs(x))
        if g == 1:
            return 1
    return g


def _inv_mod(a: int, q: int) -> int:
    return pow(a % q, q - 2, q)


def mat_mul_fq(A: list[list[int]], B: list[list[int]], q: int) -> list[list[int]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [
        [sum(A[i][r] * B[r][j] for r in range(k)) % q for j in range(m)]
        for i in range(n)
    ]


def mat_inv_fq(M: list[list[int]], q: int) -> list[list[int]]:
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] % q != 0), None)
        if piv is None:
            raise ValueError(f"Singular {n}x{n} matrix over F_{q}")
        A[col], A[piv] = A[piv], A[col]
        inv = _inv_mod(A[col][col], q)
        A[col] = [(x * inv) % q for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [(A[r][c] - fac * A[col][c]) % q for c in range(2 * n)]
    return [row[n:] for row in A]


def charpoly_fq_berkowitz(M: list[list[int]], q: int) -> list[int]:
    """Division-free exact Berkowitz algorithm for det(x I - M) in F_q[x].
    Returns monic coefficients [c_n, c_{n-1}, ..., c_0] (highest degree first).
    Works identically for all primes q >= 2 (no division by k needed).
    """
    n = len(M)
    p = [1]
    for r in range(n - 1, -1, -1):
        m = n - 1 - r
        a = M[r][r] % q
        t = [1, (-a) % q]
        if m > 0:
            v = [M[r + 1 + i][r] % q for i in range(m)]
            for _ in range(m):
                rv = sum(M[r][r + 1 + i] * v[i] for i in range(m)) % q
                t.append((-rv) % q)
                nv = [0] * m
                for i in range(m):
                    row = M[r + 1 + i]
                    nv[i] = sum(row[r + 1 + j] * v[j] for j in range(m)) % q
                v = nv
        new_p = [0] * (len(p) + 1)
        for i in range(len(new_p)):
            s = 0
            for j in range(min(i + 1, len(t))):
                if i - j < len(p):
                    s += t[j] * p[i - j]
            new_p[i] = s % q
        p = new_p
    return p


def factor_linear_fq(poly: list[int], q: int) -> tuple[dict[int, int], list[int]]:
    """Factor monic polynomial over F_q (highest-degree first) into linear roots and remainder."""
    p = list(poly)
    roots: Counter[int] = Counter()
    for r in range(q):
        while len(p) > 1:
            val = 0
            for c in p:
                val = (val * r + c) % q
            if val != 0:
                break
            roots[r] += 1
            quot = [p[0]]
            for c in p[1:-1]:
                quot.append((quot[-1] * r + c) % q)
            p = quot
    return dict(sorted(roots.items())), p


def certify_two_prime_abs_irreducibility(
    q: int,
    g1_label: str,
    g1_tr: int,
    g1_det: int,
    g2_label: str,
    g2_tr: int,
    g2_det: int,
) -> dict[str, Any]:
    """Test the two discriminants in Paper 5's irreducibility criterion.

    The implication assumes F_q-valued trace and determinant on the whole group.
    The two Frobenius values alone cannot verify this hypothesis.
    """
    assert q >= 3, "Requires odd prime q"
    d1 = (g1_tr * g1_tr - 4 * g1_det) % q
    d2 = (g2_tr * g2_tr - 4 * g2_det) % q
    squares = {(s * s) % q for s in range(q)}
    nonzero_squares = {(s * s) % q for s in range(1, q)}
    d1_nonsq = d1 not in squares
    d2_nz_sq = d2 in nonzero_squares
    sqrt_d2 = next((s for s in range(1, q) if (s * s) % q == d2), None)
    return {
        "modulus_q": q,
        "hypothesis": "Trace and determinant take values in F_q on the entire group.",
        "g1_label": g1_label,
        "g1_tr_mod_q": g1_tr % q,
        "g1_det_mod_q": g1_det % q,
        "g1_disc_mod_q": d1,
        "g1_disc_is_nonsquare": d1_nonsq,
        "g2_label": g2_label,
        "g2_tr_mod_q": g2_tr % q,
        "g2_det_mod_q": g2_det % q,
        "g2_disc_mod_q": d2,
        "g2_disc_is_nonzero_square": d2_nz_sq,
        "g2_disc_sqrt": sqrt_d2,
        "two_prime_criterion_satisfied": bool(d1_nonsq and d2_nz_sq),
    }


# ==============================================================================
# 2. Exact Mod-q Torsion Cohomology & Sczech Cup Surjection Certifier
# ==============================================================================

def _matrix_product_mod(x, y, q):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % q, (a*f+b*h) % q, (c*e+d*g) % q, (c*f+d*h) % q)


def certify_gaussian_image(spec: dict) -> dict:
    """Check the finite steps in the two large-image arguments of Paper 05.

    Galois attachment, descent and unramifiedness outside S are proved in
    the manuscript. This calculation uses only the recorded scalar actions.
    """
    q = spec["modulus_q"]
    key = (tuple(spec["level"]), q)
    if spec["ring"] != "zi" or spec["auxiliary"]["commutant_dimension"] != 1:
        raise ValueError("A scalar Gaussian system is required")
    records = {tuple(p["normalized_prime"]): p for p in spec["hecke_spectra"]}

    def datum(pi):
        v = records[pi]
        t, d = v["interior_scalar_mod_q"], v["norm"] % q
        if t is None or d == 0 or v["norm"] in (2, sum(z*z for z in spec["level"])):
            raise ValueError("Not a good Frobenius witness")
        return t, d

    if key == ((5, 2), 3):
        t, d = datum((-1, -2))
        a = (0, -d % q, 1, t)
        p = (1, 0, 0, 1)
        for k in range(1, 5):
            p = _matrix_product_mod(a, p, q)
            if (p[0] == p[3] and p[1] == p[2] == 0) != (k == 4):
                raise AssertionError("Expected projective order four")
        if p != (2, 0, 0, 2):
            raise AssertionError("Missing scalar generator")

        # A quadratic extension unramified outside 2,3,29 is generated
        # by a square root of a product of the five indicated S-units.
        basis = [(0, 1), (1, 1), (3, 0), (5, 2), (5, -2)]
        primes = [(-1, -2), (3, 2), (1, 4), (-1, 6), (-1, -6)]
        rows = []
        for pi in primes:
            if datum(pi)[0] == 0:
                raise AssertionError("A Cartan witness needs nonzero trace")
            norm = bcp.gauss_norm(pi)
            i = -pi[0]*pow(pi[1], -1, norm) % norm
            if (i*i+1) % norm or any(norm % x == 0 for x in range(2, math.isqrt(norm)+1)):
                raise AssertionError("Invalid split prime")
            values = [pow(a+b*i, (norm-1)//2, norm) for a, b in basis]
            if any(x not in (1, norm-1) for x in values):
                raise AssertionError("Invalid residue symbol")
            rows.append([int(x == norm-1) for x in values])
        if _rank_fq(rows, 2) != len(basis):
            raise AssertionError("A quadratic character remains possible")
        return {"projective_order": 4, "quadratic_basis": list(map(list, basis)),
                "nonzero_trace_primes": list(map(list, primes)), "residue_bits": rows,
                "residue_rank": 5, "image_order": 48}

    if key == ((6, 1), 5):
        t, d = datum((3, 2))
        u, v = datum((3, -2))
        # Fix the nonsplit element in companion form. Exhaust the other
        # matrix with the required trace and determinant in this same basis.
        if (t*t-4*d) % q in {x*x % q for x in range(q)}:
            raise AssertionError("First element is not nonsplit")
        a = (0, -d % q, 1, t)
        orders = Counter()
        for b in itertools.product(range(q), repeat=4):
            if (b[0]+b[3]) % q != u or (b[0]*b[3]-b[1]*b[2]) % q != v:
                continue
            seen = {(1, 0, 0, 1)}
            todo = deque(seen)
            while todo:
                g = todo.popleft()
                for h in (a, b):
                    gh = _matrix_product_mod(g, h, q)
                    if gh not in seen:
                        seen.add(gh)
                        todo.append(gh)
            orders[len(seen)] += 1
        if orders != {480: 30}:
            raise AssertionError("The pair may generate a proper subgroup")
        return {"companion_matrix": list(a), "second_trace": u, "second_determinant": v,
                "second_matrices_checked": 30, "image_order": 480}

    raise ValueError("The image tests apply only to the two specified systems")


# Zero-based pairs in the concatenated Gaussian basis (x_0,...,x_5,y_0,...,y_5).
_GAUSSIAN_CUP = {(4, 8): 1, (5, 9): 1, (2, 10): -1, (3, 11): -1}


def verify_gaussian_boundary_relation() -> None:
    """Verify both bilinear cancellations in Lemma 2.1 using only level two."""
    cx = bcp.build_zi_bianchi_complex(None)

    def periods(matrix):
        values = [bcp._zi_weighted_base_values(matrix(m)) for m in cx["gens"]]
        if any(z % 256 for row in values for z in row):
            raise AssertionError("Expected integral Gaussian characters")
        return [
            [[sum(sign * v[g] for g, sign in word) // 256 for word in torus]
             for torus in cx["tori"]]
            for v in zip(*values)
        ]

    x = periods(lambda m: m)
    if len(x) != 6 or len(cx["tori"]) != 6:
        raise AssertionError("Expected six Gaussian characters and six base cusps")
    for unit in ((1, 0), (0, 1)):
        def conjugate(m):
            (a, b), (c, d) = m
            return ((d, bcp.gauss_neg(bcp.gauss_div_exact(c, unit))),
                    (bcp.gauss_neg(bcp.gauss_mul(unit, b)), a))

        slopes = x + periods(conjugate)
        for cusp in range(6):
            determinant = dot = 0
            for (j, k), sign in _GAUSSIAN_CUP.items():
                a, b = slopes[j][cusp]
                c, d = slopes[k][cusp]
                determinant += sign * (a*d - b*c)
                dot += sign * (a*c + b*d)
            if determinant or dot:
                raise AssertionError(f"Nonzero Gaussian boundary at {unit}, cusp {cusp}")


def _build_complex_and_primitive_eis(ring: str, level: tuple[int, int]):
    if ring == "zi":
        cx = bcp.build_zi_bianchi_complex(level)
        eis, eval_fast, _ = bcp.build_zi_orbit_averaged_sczech_basis(cx)
    elif ring == "o7":
        cx = bcp.build_o7_bianchi_complex(level)
        eis, eval_fast, _ = bcp.build_o7_branch_orbit_sczech_basis(cx)
    elif ring == "zw":
        cx = bcp.build_zw_bianchi_complex(level)
        eis = bcp.build_zw_j3_transfer_basis(cx)
        eval_fast = None
    else:
        raise ValueError(f"Unknown ring {ring}")
    gcds = [_gcd_list(v) for v in eis]
    eis_p = [[x // g for x in v] for v, g in zip(eis, gcds)]
    return cx, eis_p, eval_fast, gcds


def _cup_boundary_row(ua: list[int], ub: list[int], tori: list) -> list[int]:
    """Ordinary cup on each oriented torus. Antisymmetrization doubles this row."""
    row = []
    for uw, vw in tori:
        u1 = sum(s * ua[g] for g, s in uw)
        v1 = sum(s * ua[g] for g, s in vw)
        u2 = sum(s * ub[g] for g, s in uw)
        v2 = sum(s * ub[g] for g, s in vw)
        row.append(u1 * v2 - v1 * u2)
    return row


def _rank_fq(rows: list[list[int]], q: int) -> int:
    return len(bcp.sparse_rref_mod([dict(enumerate(row)) for row in rows], q))


def _scalar_on_boundary_kernel(
    X: list[list[int]], boundary: list[list[int]], q: int, roots: dict[int, int]
) -> int | None:
    """Find a with vX = av for every row v satisfying vB = 0, if unique.

    This holds iff adjoining the columns of X-aI to B preserves its rank.
    Characteristic roots supply candidates only, including when a Jordan block
    or a coincident boundary eigenvalue makes multiplicities inconclusive.
    """
    rank = _rank_fq(boundary, q)
    if rank == len(boundary):
        return None
    for a in roots:
        augmented = [b + row for b, row in zip(boundary, X, strict=True)]
        for i, row in enumerate(augmented):
            row[len(boundary[i]) + i] -= a
        if _rank_fq(augmented, q) == rank:
            return a
    return None


def _ordered_columns(cx, characters):
    """Ordinary signed bar cups, including the inverse-edge correction."""
    columns = []
    for u, v in itertools.combinations(characters, 2):
        col = {}
        for j, word in enumerate(cx["rels"]):
            s = value = 0
            for g, sign in word:
                if sign < 0:
                    value += u[g]*v[g]
                value += sign*s*v[g]
                s += sign*u[g]
            if value:
                col[j] = value
        columns.append(col)
    return columns


def _saturated_basis(characters):
    from flint import fmpz_mat

    y = fmpz_mat(characters).transpose()
    rows = sorted(set(tuple(r) for r in y.tolist()))
    r = fmpz_mat([row for row in fmpz_mat(rows).hnf().tolist() if any(row)])
    basis, denominator = (y*r.inv()).numer_denom()
    if denominator != 1:
        raise AssertionError("Failed to normalize character lattice")
    return [[int(x) for x in col] for col in basis.transpose().tolist()]


def certify_torsion_cup_surjection(
    ring: str,
    level: tuple[int, int],
    moduli: list[int],
) -> dict[str, Any]:
    """Certify exact H_1(Gamma, Z)[q] torsion dimensions and mod-q Sczech cup-product
    ranks (separating boundary rank drop from interior/torsion rank) for all moduli q.
    """
    cx, eis_p, _, contents = _build_complex_and_primitive_eis(ring, level)
    ng = len(cx["gens"])
    rels = cx["rels"]
    d_eis = len(eis_p)

    d1_int = [{} for _ in range(ng)]
    for ri, rel in enumerate(rels):
        for g, sgn in rel:
            d1_int[g][ri] = d1_int[g].get(ri, 0) + sgn
    d1_int = [{k: v for k, v in d.items() if v != 0} for d in d1_int if any(v != 0 for v in d.values())]

    cup_int: list[dict[int, int]] = []
    tori_int: list[dict[int, int]] = []
    for a in range(d_eis):
        for b in range(a + 1, d_eis):
            ua, ub = eis_p[a], eis_p[b]
            row: dict[int, int] = {}
            for ri, rel in enumerate(rels):
                pu = pv = acc = 0
                for g, sgn in rel:
                    ug = ua[g] * sgn
                    vg = ub[g] * sgn
                    acc += pu * vg - pv * ug
                    pu += ug
                    pv += vg
                if acc:
                    row[ri] = acc
            cup_int.append(row)
            tori_int.append(dict(enumerate(_cup_boundary_row(ua, ub, cx["tori"]))))

    # Compute the integral presentation first, including its nonunit pivots.
    from .bianchi_torsion_lattices import integral_torsion_cups

    # The same four mixed cups in the primitive basis at all Gaussian levels.
    if ring == "zi" and any(g != 1 for g in contents):
        raise AssertionError("Gaussian cup formula requires the unscaled pullbacks")
    integral = integral_torsion_cups(
        cx, eis_p, cup_int, tori_int, combination=_GAUSSIAN_CUP if ring == "zi" else None,
    )
    rk_d1_0 = integral["relator_rank"]
    rk_tot_0 = integral["cup_rank"]
    rk_b_0 = integral["boundary_rank"]
    b1_Q = ng - rk_d1_0
    b2_Q = b1_Q - 1
    cusps = len(cx["tori"])
    b1_cusp = b1_Q - cusps

    mod_results: dict[str, Any] = {}
    for q in moduli:
        d1_q = [{k: v % q for k, v in d.items() if v % q} for d in d1_int]
        rk_d1_q = len(bcp.sparse_rref_mod(d1_q, q))
        h1_tors_q = rk_d1_0 - rk_d1_q
        dim_h2_fq = (ng - rk_d1_q) - 1
        columns = _ordered_columns(cx, eis_p) if q == 2 else cup_int
        cup_q = [{k: v % q for k, v in d.items() if v % q} for d in columns]
        rk_tot_q = len(bcp.sparse_rref_mod(d1_q + cup_q, q)) - rk_d1_q
        rk_b_q = len(bcp.sparse_rref_mod([{k: v % q for k, v in d.items() if v % q} for d in tori_int], q))
        def length_mod(factors):
            return sum(d % q == 0 for d in factors)

        t = length_mod(integral["torsion_smith"])
        layers = {}
        for tag in ("chosen_characters", "saturated_characters"):
            quot = integral[tag]
            free = rk_tot_0 - length_mod(quot["free_quotient"])
            pure = t - length_mod(quot["torsion_quotient"])
            total = rk_tot_0 + t - length_mod(quot["total_quotient"])
            layers[tag] = {
                "free_rank": free,
                "torsion_from_integral_torsion": pure,
                "torsion_from_divisible_free_part": total - free - pure,
                "invisible_torsion": length_mod(quot["torsion_in_image"]) - pure,
                "total_rank": total,
                "boundary_rank": rk_b_0 - length_mod(quot["boundary_quotient"]),
            }
            if min(layers[tag].values()) < 0:
                raise AssertionError("Inconsistent integral cup filtration")
        if q == 2:
            # Alternating cochains have zero class in characteristic two.
            ordered = _ordered_columns(cx, _saturated_basis(eis_p))
            direct = len(bcp.sparse_rref_mod(d1_q + ordered, q)) - rk_d1_q
            if direct != layers["saturated_characters"]["total_rank"]:
                raise AssertionError("Ordinary mod-two cup rank disagrees with the lattice")
        chosen = layers["chosen_characters"]
        if (t, chosen["total_rank"], chosen["boundary_rank"]) != (h1_tors_q, rk_tot_q, rk_b_q):
            raise AssertionError("Smith factors and independent modular reductions disagree")
        mod_results[str(q)] = {
            "layers": layers,
            "q": q,
            "dim_H1_tors_Fq": h1_tors_q,
            "dim_H2_Fq": dim_h2_fq,
            "bdry_rank_Fq": rk_b_q,
            "bdry_rank_drop": rk_b_0 - rk_b_q,
            "sczech_cup_rank_Fq": rk_tot_q,
            "torsion_jump_above_Q": rk_tot_q - rk_tot_0,
            "interior_rank_Fq": rk_tot_q - rk_b_q,
            "surjects_full_H2_Fq": (rk_tot_q == dim_h2_fq),
        }

    return {
        "ring": ring,
        "level": list(level),
        "index": cx["index"],
        "cusps": cusps,
        "n_gens": ng,
        "n_rels": len(rels),
        "b1_Q": b1_Q,
        "b2_Q": b2_Q,
        "b1_cusp_Q": b1_cusp,
        "acuspidal": (b1_cusp == 0),
        "Q_bdry_rank": rk_b_0,
        "integral": integral,
        "Q_total_cup_rank": rk_tot_0,
        "Q_cusp_hit": rk_tot_0 - rk_b_0,
        "moduli": mod_results,
    }


# ==============================================================================
# 3. Direct Bar-Resolution Mod-q 2-Cocycle Hecke Extractor (All 3 Rings!)
# ==============================================================================

def _conj_eint(z: tuple[int, int]) -> tuple[int, int]:
    return (z[0] - z[1], -z[1])


def _zw_divmod(a: tuple[int, int], b: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    nb = bcp.eisenstein_norm(b)
    ab = bcp.eisenstein_mul(a, _conj_eint(b))
    q0 = (2 * ab[0] + nb) // (2 * nb) if ab[0] >= 0 else -((-2 * ab[0] + nb) // (2 * nb))
    q1 = (2 * ab[1] + nb) // (2 * nb) if ab[1] >= 0 else -((-2 * ab[1] + nb) // (2 * nb))
    best_q = (q0, q1)
    best_r = bcp._e_sub(a, bcp.eisenstein_mul(best_q, b))
    best_n = bcp.eisenstein_norm(best_r)
    for d0 in (-1, 0, 1):
        for d1 in (-1, 0, 1):
            qq = (q0 + d0, q1 + d1)
            rr = bcp._e_sub(a, bcp.eisenstein_mul(qq, b))
            nn = bcp.eisenstein_norm(rr)
            if nn < best_n:
                best_n = nn
                best_q = qq
                best_r = rr
    assert best_n < nb
    return best_q, best_r


def _zw_inv_mod(z: tuple[int, int], mod: tuple[int, int]) -> tuple[int, int]:
    a, b = z, mod
    u0, u1 = (1, 0), (0, 0)
    while b != (0, 0):
        qe, r = _zw_divmod(a, b)
        a, b = b, r
        u0, u1 = u1, bcp._e_sub(u0, bcp.eisenstein_mul(qe, u1))
    assert bcp.eisenstein_norm(a) == 1
    u = bcp.eisenstein_mul(u0, _conj_eint(a))
    _, r = _zw_divmod(u, mod)
    return r


def _build_zw_rewriter(level_n: tuple[int, int], expected_gens: list):
    def kfn(m):
        return (bcp._e_mod2_key(m), bcp._e_p1_row(m[1][0], m[1][1], level_n))

    cosets = [bcp.E_I]
    k2i = {kfn(bcp.E_I): 0}
    qq = deque([0])
    act = {}
    tree = set()
    while qq:
        ci = qq.popleft()
        rep = cosets[ci]
        for gi in range(4):
            for sgn, gm in ((1, bcp._E_GENS[gi]), (-1, bcp._E_INVS[gi])):
                nxt = bcp.emat_mul(rep, gm)
                nk = kfn(nxt)
                if nk not in k2i:
                    ni = len(cosets)
                    k2i[nk] = ni
                    cosets.append(nxt)
                    qq.append(ni)
                    tree.add((ci, gi, sgn))
                    tree.add((ni, gi, -sgn))
                act[(ci, gi, sgn)] = k2i[nk]
    idx = len(cosets)
    e2g = {}
    gid = 0
    for ci in range(idx):
        for gi in range(4):
            if (ci, gi, 1) in tree:
                e2g[(ci, gi, 1)] = None
                e2g[(act[(ci, gi, 1)], gi, -1)] = None
            else:
                ni = act[(ci, gi, 1)]
                e2g[(ci, gi, 1)] = (gid, 1)
                e2g[(ni, gi, -1)] = (gid, -1)
                gid += 1
    assert gid == len(expected_gens)

    unit_to_L = {
        (1, 0): [], (0, 1): [(3, 1)], (-1, -1): [(3, -1)],
        (-1, 0): [], (0, -1): [(3, 1)], (1, 1): [(3, -1)],
    }

    def emit_T(qe: tuple[int, int]) -> list[tuple[int, int]]:
        a, b = qe
        w: list[tuple[int, int]] = []
        if a > 0:
            w.extend([(0, 1)] * a)
        elif a < 0:
            w.extend([(0, -1)] * (-a))
        if b > 0:
            w.extend([(1, 1)] * b)
        elif b < 0:
            w.extend([(1, -1)] * (-b))
        return w

    def factor_psl2(M):
        a, b = M[0]
        c, d = M[1]
        prefix: list[tuple[int, int]] = []
        while c != (0, 0):
            if bcp.eisenstein_norm(a) >= bcp.eisenstein_norm(c):
                qe, r = _zw_divmod(a, c)
                prefix.extend(emit_T(qe))
                a = r
                b = bcp._e_sub(b, bcp.eisenstein_mul(qe, d))
            else:
                prefix.append((2, -1))
                a, b, c, d = bcp._e_neg(c), bcp._e_neg(d), a, b
        prefix.extend(unit_to_L[a])
        prefix.extend(emit_T(bcp.eisenstein_mul(d, b)))
        return prefix

    def rewrite(M):
        cur = 0
        out = []
        for gi, sgn in factor_psl2(M):
            eg = e2g[(cur, gi, sgn)]
            if eg is not None:
                out.append(eg)
            cur = act[(cur, gi, sgn)]
        assert cur == 0
        return out

    return rewrite


def _interior_restrictions(boundary, operators, q):
    """Restrict row actions to ker(boundary), checking the intertwining identity."""
    from flint import nmod_mat

    def mod(rows):
        return nmod_mat([[int(x) % q for x in row] for row in rows], q)

    ns, rank = mod(boundary).transpose().nullspace()
    if rank == 0:
        raise ValueError("This level has zero interior space")
    basis = mod(ns.transpose().tolist()[:rank]).rref()[0]
    pivots = [next(j for j, x in enumerate(r) if x) for r in basis.tolist()]
    for op in operators:
        image = basis * mod(op)
        restricted = [[int(r[j]) for j in pivots] for r in image.tolist()]
        if mod(restricted) * basis != image:
            raise AssertionError("Operator failed to preserve the boundary kernel")
        yield restricted


def _commutant_dimension(generators, q):
    """Dimension of the solutions to AX = XA for all given matrices A."""
    d = len(generators[0])
    rows = [
        [int(i == k)*g[t][j] - int(t == j)*g[i][k] for k in range(d) for t in range(d)]
        for g in generators for i in range(d) for j in range(d)
    ]
    return d*d - _rank_fq(rows, q)


def _algebra_dimension(generators, q):
    """Close the span of the identity under right multiplication by the generators."""
    d = len(generators[0])
    todo = deque([[[int(i == j) for j in range(d)] for i in range(d)]])
    rows = []
    while todo:
        m = todo.popleft()
        v = list(itertools.chain.from_iterable(m))
        if _rank_fq(rows + [v], q) > len(rows):
            rows.append(v)
            todo.extend(mat_mul_fq(m, g, q) for g in generators)
    return len(rows)


def _dyadic_step(j, m):
    """Left cosets h_j = [[1, 2j], [0, 1+i]] at the Gaussian prime above 2."""
    pi = (1, 1)
    (a, b), (c, d) = m
    u = bcp.gauss_add(a, bcp.gauss_mul((2*j, 0), c))
    v = bcp.gauss_add(b, bcp.gauss_mul((2*j, 0), d))
    half = bcp.gauss_div_exact(v, (2, 0))
    k = sum(half) % 2
    z = (2*k, 0)
    h = ((u, bcp.gauss_div_exact(bcp.gauss_sub(v, bcp.gauss_mul(z, u)), pi)),
         (bcp.gauss_mul(pi, c), bcp.gauss_sub(d, bcp.gauss_mul(z, c))))

    def rep(i):
        return (((1, 0), (2*i, 0)), ((0, 0), pi))

    if bcp.gmat_mul(h, rep(k)) != bcp.gmat_mul(rep(j), m):
        raise AssertionError("Incorrect dyadic coset transition")
    return k, h


def extract_mod_q_bar_hecke_spectrum(
    ring: str,
    level: tuple[int, int],
    q: int,
    primes: list[tuple[str, tuple[int, int]]],
) -> dict[str, Any]:
    """Exact direct bar-resolution mod-q 2-cocycle Hecke spectrum extraction on any
    100%-surjective torsion manifold across Z[i], O_{-7}, and Z[omega].
    Self-certifies every mod-q 2-cycle (d_2 z == 0 mod q) and pairing invertibility.
    """
    cx, eis_p, eval_fast, gcds = _build_complex_and_primitive_eis(ring, level)
    ng = len(cx["gens"])
    rels = cx["rels"]
    nrels = len(rels)
    d_eis = len(eis_p)

    # 1. Exact d_1 RREF mod q -> b_1(F_q) and dim H^2(Gamma, F_q)
    d1_rows: list[dict[int, int]] = [{} for _ in range(ng)]
    for ri, rel in enumerate(rels):
        for g, sgn in rel:
            d1_rows[g][ri] = (d1_rows[g].get(ri, 0) + sgn) % q
    d1_rows = [{k: v for k, v in d.items() if v != 0} for d in d1_rows if any(v != 0 for v in d.values())]
    pivs = bcp.sparse_rref_mod(d1_rows, q)
    rk_d1_q = len(pivs)
    b1_fq = ng - rk_d1_q
    dim_h2_fq = b1_fq - 1

    # 2. Select dim_h2_fq independent cup classes mod (im d_1) and their free pivot cols
    cup_pairs: list[tuple[int, int]] = []
    cup_rels: list[dict[int, int]] = []
    for a in range(d_eis):
        for b in range(a + 1, d_eis):
            ua, ub = eis_p[a], eis_p[b]
            row: dict[int, int] = {}
            for ri, rel in enumerate(rels):
                pu = pv = acc = 0
                for g, sgn in rel:
                    ug = ua[g] * sgn
                    vg = ub[g] * sgn
                    acc += pu * vg - pv * ug
                    pu += ug
                    pv += vg
                v = acc % q
                if v:
                    row[ri] = v
            cup_pairs.append((a, b))
            cup_rels.append(row)

    ext_pivs = {c: dict(r) for c, r in pivs.items()}
    sel_cup_idx: list[int] = []
    sel_free_cols: list[int] = []
    for idx_c, raw_row in enumerate(cup_rels):
        row = dict(raw_row)
        for pcol in sorted(ext_pivs.keys()):
            if pcol in row:
                fac = row[pcol]
                for k, v in ext_pivs[pcol].items():
                    nv = (row.get(k, 0) - fac * v) % q
                    if nv:
                        row[k] = nv
                    elif k in row:
                        del row[k]
        if row:
            pcol = min(row.keys())
            inv = _inv_mod(row[pcol], q)
            ext_pivs[pcol] = {k: (v * inv) % q for k, v in row.items()}
            sel_cup_idx.append(idx_c)
            sel_free_cols.append(pcol)
            if len(sel_cup_idx) == dim_h2_fq:
                break

    if len(sel_cup_idx) != dim_h2_fq:
        raise AssertionError(
            f"Expected 100% surjection ({dim_h2_fq}), got {len(sel_cup_idx)} on {ring} {level} mod {q}"
        )

    # 3. Back-substitute and self-certify exactly dim_h2_fq dual mod-q 2-cycles
    sorted_pivs = sorted(pivs.keys(), reverse=True)
    cycles: list[dict[int, int]] = []
    for f in sel_free_cols:
        z: dict[int, int] = {f: 1}
        for pcol in sorted_pivs:
            s = sum(v * z[k] for k, v in pivs[pcol].items() if k != pcol and k in z) % q
            if s:
                z[pcol] = (-s) % q
        chk: dict[int, int] = {}
        for ri, coeff in z.items():
            for g, sgn in rels[ri]:
                chk[g] = (chk.get(g, 0) + coeff * sgn) % q
        if not all(v == 0 for v in chk.values()):
            raise AssertionError("Self-certification failed: d_2(z) != 0 mod q")
        cycles.append(z)

    M_pair = [
        [sum(coeff * cup_rels[sel_cup_idx[r]].get(ri, 0) for ri, coeff in cycles[c].items()) % q for c in range(dim_h2_fq)]
        for r in range(dim_h2_fq)
    ]
    M_pair_inv = mat_inv_fq(M_pair, q)
    sel_pairs = [cup_pairs[i] for i in sel_cup_idx]
    boundary = [
        [(2 * x) % q for x in _cup_boundary_row(eis_p[a], eis_p[b], cx["tori"])]
        for a, b in sel_pairs
    ]
    boundary_rank = _rank_fq(boundary, q)
    joint_constraints = [[] for _ in sel_pairs]

    used_rels: set[int] = set()
    for z in cycles:
        used_rels.update(z.keys())
    used_gens: set[int] = set()
    for ri in used_rels:
        for g, _ in rels[ri]:
            used_gens.add(g)

    # Use Paper 04's checked good-prime transport on the selected cycles.
    inputs = {"pairs": cup_pairs, "indep_pair_indices": sel_cup_idx, "z_cycles": cycles}
    auxiliary = None
    if ring == "zi":
        gens = cx["gens"]
        act = cx["act"]
        e2g = cx["e2g"]
        phi_cache = {}

        def eval_phi(m):
            if m in phi_cache:
                return phi_cache[m]
            w = []
            cur = 0

            def step(i, sign):
                nonlocal cur
                key = cur, i, sign
                if e2g[key] is not None:
                    w.append(e2g[key])
                cur = act[key]

            for letter, z in bcp.factor_sl2_zi(m):
                if letter == "S":
                    step(2, 1)
                else:
                    for idx, coord in enumerate(z):
                        for _ in range(abs(coord)):
                            step(idx, 1 if coord > 0 else -1)
            if cur != 0:
                raise AssertionError("Gaussian factor does not belong to the level")
            vec = [sum(sgn*v[g] for g, sgn in w) for v in eis_p]
            phi_cache[m] = vec
            return vec

        arithmetic = dict(
            norm=bcp.gauss_norm, mod=bcp.gauss_mod_ideal, div=bcp.gauss_div_exact,
            inv=bcp.gauss_inv_mod, mul=bcp.gauss_mul, sub=bcp.gauss_sub,
            matmul=bcp.gmat_mul, mod2_key=bcp._gauss_mod2_key,
        )
        units = [(1, 0), (0, 1)]
    elif ring == "o7":
        def eval_phi(m):
            return [bcp._checked_division(x, g) for x, g in zip(eval_fast(m), gcds, strict=True)]

        arithmetic = dict(
            norm=bcp.o7_norm, mod=bcp.o7_mod_ideal, div=bcp.o7_div_exact, inv=bcp.o7_inv_mod,
            mul=bcp.o7_mul, sub=bcp.o7_sub, matmul=bcp.m7_mul, mod2_key=bcp._o7_mod2_key,
        )
        units = [(1, 0)]
    else:
        rewrite_zw = _build_zw_rewriter(level, cx["gens"])

        def eval_phi(m):
            w = rewrite_zw(m)
            return [sum(sgn*v[g] for g, sgn in w) for v in eis_p]

        arithmetic = dict(
            norm=bcp.eisenstein_norm, mod=bcp._e_mod_ideal, div=bcp._e_div_exact, inv=_zw_inv_mod,
            mul=bcp.eisenstein_mul, sub=bcp._e_sub, matmul=bcp.emat_mul, mod2_key=bcp._e_mod2_key,
        )
        units = [(1, 0), (0, 1), (-1, -1)]

    def operator_matrix(n_cos, coset_step):
        """Auxiliary Gaussian correspondences on the same detecting cycles."""
        steps, inverse, periods = {}, {}, {}
        for g in used_gens:
            sp, sn, pp = [], [None]*n_cos, []
            for j in range(n_cos):
                nj, h = coset_step(j, gens[g])
                if sn[nj] is not None or cx["kfn"](h) != cx["kfn"](bcp.G_I):
                    raise AssertionError("Invalid auxiliary coset or level")
                sp.append(nj)
                sn[nj] = j
                pp.append(eval_phi(h))
            steps[g], inverse[g], periods[g] = sp, sn, pp

        rel_hecke = {}
        for ri in used_rels:
            vals = [0]*dim_h2_fq
            for j0 in range(n_cos):
                j = j0
                pref = [0]*d_eis
                for g, sgn in rels[ri]:
                    if sgn == -1:
                        j = inverse[g][j]
                    pv = periods[g][j]
                    for idx_p, (a, b) in enumerate(sel_pairs):
                        vals[idx_p] += sgn*(pref[a]*pv[b] - pref[b]*pv[a])
                    for k in range(d_eis):
                        pref[k] += sgn*pv[k]
                    if sgn == 1:
                        j = steps[g][j]
                if j != j0 or any(pref):
                    raise AssertionError("Auxiliary relator transport did not close")
            rel_hecke[ri] = vals

        M_h = [
            [sum(coeff * rel_hecke[ri][r_idx] for ri, coeff in cycles[zi].items()) % q for zi in range(dim_h2_fq)]
            for r_idx in range(dim_h2_fq)
        ]
        return mat_mul_fq(M_h, M_pair_inv, q)

    deck = []
    parity_dimensions = {}
    if ring == "zi" and q % 2:
        # Conjugation by each upper translation is a one-coset operator.
        # On the boundary kernel a one-dimensional common sign space gives
        # a prime-field eigenline for every commuting good Hecke operator.
        for translation in (bcp.G_A, bcp.G_U):  # shifts by 1 and i, respectively
            inverse = bcp.gmat_inv(translation)

            def deck_step(j, m):
                return j, bcp.gmat_mul(bcp.gmat_mul(translation, m), inverse)

            D = operator_matrix(1, deck_step)
            assert mat_mul_fq(D, D, q) == [
                [int(i == j) for j in range(dim_h2_fq)] for i in range(dim_h2_fq)
            ]
            deck.append(D)
        assert mat_mul_fq(deck[0], deck[1], q) == mat_mul_fq(deck[1], deck[0], q)
        for signs in ("++", "+-", "-+", "--"):
            constraints = [row.copy() for row in boundary]
            for sign, D in zip(signs, deck, strict=True):
                value = 1 if sign == "+" else -1
                for i, row in enumerate(D):
                    constraints[i].extend(x - value * (i == j) for j, x in enumerate(row))
            parity_dimensions[signs] = dim_h2_fq - _rank_fq(constraints, q)
        assert sum(parity_dimensions.values()) == dim_h2_fq - boundary_rank

        # The lower translation reduces to [[1,0],[1,1]] at level two.
        lam = level if level[0] % 2 else bcp.gauss_mul((0, 1), level)
        lower = (((1, 0), (0, 0)), (lam, (1, 0)))
        li = bcp.gmat_inv(lower)

        def lower_step(j, m):
            return j, bcp.gmat_mul(bcp.gmat_mul(lower, m), li)

        deck.extend((operator_matrix(1, lower_step), operator_matrix(2, _dyadic_step)))
        def unit_step(j, m):
            (a, b), (c, d) = m
            return j, ((a, bcp.gauss_mul((0, 1), b)), (bcp.gauss_mul((0, -1), c), d))

        unit = operator_matrix(1, unit_step)
        local = list(_interior_restrictions(boundary, deck, q))
        unit_local = next(_interior_restrictions(boundary, [unit], q))
        unit_fixed = len(unit_local) - _rank_fq([
            [x - int(i == j) for j, x in enumerate(r)] for i, r in enumerate(unit_local)
        ], q)
        deck.append(unit)
        auxiliary = {
            "interior_matrices": dict(zip(("T_1", "T_i", "lower", "dyadic"), local, strict=True)),
            "diagonal_unit": unit_local,
            "unit_fixed_dimension": unit_fixed,
            "deck_commutant_dimension": _commutant_dimension(local[:3], q),
            "commutant_dimension": _commutant_dimension(local, q),
            "generated_algebra_dimension": _algebra_dimension(local, q),
        }

    spectra: list[dict[str, Any]] = []
    for plbl, pi in primes:
        pi_use = next(z for u in units if (z := arithmetic["mul"](pi, u))[0] % 2 and z[1] % 2 == 0)
        Np = arithmetic["norm"](pi_use)
        pairing = bcp._hecke_cup_pairings(cx, pi_use, eval_phi, inputs, **arithmetic)
        X = mat_mul_fq(pairing, M_pair_inv, q)
        if mat_mul_fq(X, M_pair, q) != [[x % q for x in row] for row in pairing]:
            raise AssertionError("Incorrect operator in the selected cup basis")
        for D in deck:
            assert mat_mul_fq(X, D, q) == mat_mul_fq(D, X, q)
        cp = charpoly_fq_berkowitz(X, q)
        roots, rem = factor_linear_fq(cp, q)
        eis = (Np + 1) % q
        boundary_is_eis = mat_mul_fq(X, boundary, q) == [
            [(eis * x) % q for x in row] for row in boundary
        ]
        if not boundary_is_eis:
            raise AssertionError("Unexpected action on the boundary")
        interior = next(_interior_restrictions(boundary, [X], q))
        shifted = [[x-eis*(i == j) for j, x in enumerate(r)] for i, r in enumerate(interior)]
        scalar = _scalar_on_boundary_kernel(X, boundary, q, roots)
        if scalar is not None:
            for i, row in enumerate(X):
                joint_constraints[i].extend(x - scalar * (i == j) for j, x in enumerate(row))
        spectra.append({
            "prime_label": plbl,
            "prime": list(pi),
            "normalized_prime": list(pi_use),
            "interior_ranks_after_degree_shift": [
                _rank_fq(shifted, q), _rank_fq(mat_mul_fq(shifted, shifted, q), q),
            ],
            "norm": Np,
            "eis_eigenvalue_mod_q": eis,
            "boundary_action_is_eisenstein": boundary_is_eis,
            "interior_scalar_mod_q": scalar,
            "charpoly_roots_mod_q": {str(k): v for k, v in roots.items()},
            "remaining_factor": rem,
            "splits_completely_over_Fq": (rem == [1]),
        })

    return {
        "ring": ring,
        "level": list(level),
        "modulus_q": q,
        "index": cx["index"],
        "b1_Fq": b1_fq,
        "dim_H2_Fq": dim_h2_fq,
        "boundary_rank": boundary_rank,
        "interior_dimension": dim_h2_fq - boundary_rank,
        "interior_deck_sign_dimensions": parity_dimensions,
        "auxiliary": auxiliary,
        "joint_eigenspace_dimension": (
            dim_h2_fq - _rank_fq(joint_constraints, q)
            if spectra and all(s["interior_scalar_mod_q"] is not None for s in spectra)
            else None
        ),
        "surjects_full_H2_Fq": True,
        "n_certified_mod_q_cycles": len(cycles),
        "hecke_spectra": spectra,
    }


# ==============================================================================
# 4. Exact Three-Ring Representation Character Tables (Sym^2 & Wedge^2)
# ==============================================================================

def certify_three_rings_sym2_wedge2_tables() -> dict[str, Any]:
    """Exact character inner products for V_0 = H^1(Gamma(2), Q) in all three rings."""
    # O_{-7}: S_3 x S_3 on V_9 = (1 + std) x (1 + std)
    s3_cls = [("1", 1), ("2", 3), ("3", 2)]
    s3_sq = {"1": "1", "2": "1", "3": "3"}
    s3_irr = {"1": {"1": 1, "2": 1, "3": 1}, "sgn": {"1": 1, "2": -1, "3": 1}, "std": {"1": 2, "2": 0, "3": -1}}
    f3 = {"1": 3, "2": 1, "3": 0}
    o7_tab = {}
    for n1, c1 in s3_irr.items():
        for n2, c2 in s3_irr.items():
            ms = mw = 0
            for g1, sz1 in s3_cls:
                for g2, sz2 in s3_cls:
                    v = f3[g1] * f3[g2]
                    v2 = f3[s3_sq[g1]] * f3[s3_sq[g2]]
                    chi = c1[g1] * c2[g2]
                    ms += sz1 * sz2 * ((v * v + v2) // 2) * chi
                    mw += sz1 * sz2 * ((v * v - v2) // 2) * chi
            assert ms % 36 == 0 and mw % 36 == 0
            o7_tab[f"{n1}x{n2}"] = {"dim": c1["1"] * c2["1"], "mult_Sym2": ms // 36, "mult_Wedge2": mw // 36}

    # Z[i]: S_4 on V_6 = V_3 + V_3*sgn (all L = -1)
    s4_cls = [("1", 1), ("2", 6), ("22", 3), ("3", 8), ("4", 6)]
    s4_sq = {"1": "1", "2": "1", "22": "1", "3": "3", "4": "22"}
    s4_irr = {
        "1": {"1": 1, "2": 1, "22": 1, "3": 1, "4": 1},
        "sgn": {"1": 1, "2": -1, "22": 1, "3": 1, "4": -1},
        "V2": {"1": 2, "2": 0, "22": 2, "3": -1, "4": 0},
        "V3": {"1": 3, "2": 1, "22": -1, "3": 0, "4": -1},
        "V3*sgn": {"1": 3, "2": -1, "22": -1, "3": 0, "4": 1},
    }
    v6 = {g: s4_irr["V3"][g] + s4_irr["V3*sgn"][g] for g, _ in s4_cls}
    zi_tab = {}
    for nm, c in s4_irr.items():
        ms = mw = 0
        for g, sz in s4_cls:
            v = v6[g]
            v2 = v6[s4_sq[g]]
            ms += sz * ((v * v + v2) // 2) * c[g]
            mw += sz * ((v * v - v2) // 2) * c[g]
        assert ms % 24 == 0 and mw % 24 == 0
        zi_tab[nm] = {"dim": c["1"], "mult_Sym2": ms // 24, "mult_Wedge2": mw // 24}

    # Z[omega]: A_5 on V_5 = chi_5 = (5, 1, -1, 0, 0); note V_5(5A)=V_5(5B)=0 so all sums are exact integers!
    a5_cls = [("1A", 1), ("2A", 15), ("3A", 20)]
    a5_sq = {"1A": "1A", "2A": "1A", "3A": "3A"}
    a5_irr_123 = {
        "1": {"1A": 1, "2A": 1, "3A": 1},
        "V3": {"1A": 3, "2A": -1, "3A": 0},
        "V3p": {"1A": 3, "2A": -1, "3A": 0},
        "V4": {"1A": 4, "2A": 0, "3A": 1},
        "V5": {"1A": 5, "2A": 1, "3A": -1},
    }
    v5 = a5_irr_123["V5"]
    zw_tab = {}
    for nm, c in a5_irr_123.items():
        ms = mw = 0
        for g, sz in a5_cls:
            v = v5[g]
            v2 = v5[a5_sq[g]]
            ms += sz * ((v * v + v2) // 2) * c[g]
            mw += sz * ((v * v - v2) // 2) * c[g]
        assert ms % 60 == 0 and mw % 60 == 0
        zw_tab[nm] = {"dim": c["1A"], "mult_Sym2": ms // 60, "mult_Wedge2": mw // 60}

    return {
        "Z_omega_A5_V5": zw_tab,
        "Z_i_S4_V6": zi_tab,
        "O_m7_S3xS3_V9": o7_tab,
        "trivial_wedge2_zero_all_three_rings": (
            zw_tab["1"]["mult_Wedge2"] == 0
            and zi_tab["1"]["mult_Wedge2"] == 0
            and o7_tab["1x1"]["mult_Wedge2"] == 0
        ),
    }


# ==============================================================================
# 5. Exact Odd-Prime Lutz Mordell-Weil Certificates Over Q(i)
# ==============================================================================

class Qi:
    """Exact Gaussian rational a + b*i with Fraction coordinates."""
    __slots__ = ("r", "i")

    def __init__(self, r: int | Fraction, i: int | Fraction = 0):
        self.r = Fraction(r)
        self.i = Fraction(i)

    def __add__(self, o: Qi) -> Qi:
        return Qi(self.r + o.r, self.i + o.i)

    def __sub__(self, o: Qi) -> Qi:
        return Qi(self.r - o.r, self.i - o.i)

    def __neg__(self) -> Qi:
        return Qi(-self.r, -self.i)

    def __mul__(self, o: Qi) -> Qi:
        return Qi(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r)

    def __truediv__(self, o: Qi) -> Qi:
        d = o.r * o.r + o.i * o.i
        return Qi((self.r * o.r + self.i * o.i) / d, (self.i * o.r - self.r * o.i) / d)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Qi) and self.r == o.r and self.i == o.i

    def denom_lcm(self) -> int:
        return math.lcm(self.r.denominator, self.i.denominator)

    def odd_part_denom(self) -> int:
        d = self.denom_lcm()
        while d % 2 == 0:
            d //= 2
        return d

    def to_str(self) -> str:
        return f"({self.r}) + ({self.i})*i"


def _ec_add_qi(c: tuple[Qi, Qi, Qi, Qi, Qi], P1, P2):
    a1, a2, a3, a4, a6 = c
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if y1 + y2 + a1 * x1 + a3 == Qi(0):
            return None
        lam = (Qi(3) * x1 * x1 + Qi(2) * a2 * x1 + a4 - a1 * y1) / (Qi(2) * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - (y1 - lam * x1) - a3
    return (x3, y3)


def _verify_on_qi(c: tuple[Qi, Qi, Qi, Qi, Qi], P) -> bool:
    a1, a2, a3, a4, a6 = c
    x, y = P
    return y * y + a1 * x * y + a3 * y == x * x * x + a2 * x * x + a4 * x + a6


def certify_mordell_weil_points() -> dict[str, Any]:
    """Exact odd-prime Lutz formal-group infinite-order proofs for all three missed
    symmetry-allowed V3*sgn curves over Q(i), plus exact torsion certificates for
    E_{5+4i}^HIT (order 3) and E_{7+2i}^HIT (order 9).
    """
    infinite_order_specs = [
        ("E_{5+4i}^MISSED", (Qi(1, 1), Qi(-3, -2), Qi(0), Qi(2, 4), Qi(0, -2)), (Qi(1), Qi(0)), 3, 13),
        ("E_{7+2i}^MISSED", (Qi(1, 1), Qi(0, 2), Qi(1, 1), Qi(-1), Qi(0)), (Qi(0), Qi(0)), 3, 29),
        ("56b1 (Z[i] lvl 7 V3*sgn-A)", (Qi(0), Qi(-1), Qi(0), Qi(0), Qi(-4)), (Qi(0), Qi(0, 2)), 5, 17),
    ]
    inf_certs = []
    for name, c, P, k_exp, odd_p in infinite_order_specs:
        assert _verify_on_qi(c, P)
        cur = P
        for k in range(1, k_exp):
            cur = _ec_add_qi(c, cur, P)
            assert cur is not None and _verify_on_qi(c, cur)
        od = cur[0].odd_part_denom()
        assert od == odd_p * odd_p, f"Expected odd denom {odd_p}^2, got {od}"
        inf_certs.append({
            "curve": name,
            "point": [P[0].to_str(), P[1].to_str()],
            "certified_multiple_k": k_exp,
            "x_kP": cur[0].to_str(),
            "y_kP": cur[1].to_str(),
            "x_denom_odd_part": od,
            "unramified_odd_prime": odd_p,
            "rank_ge_1_certified": True,
        })

    # Exact torsion points on HIT curves
    c_hit54 = (Qi(0), Qi(-6, 4), Qi(0), Qi(5, 4), Qi(0))
    T3 = (Qi(1), Qi(2, 2))
    assert _verify_on_qi(c_hit54, T3)
    T3_2 = _ec_add_qi(c_hit54, T3, T3)
    assert T3_2 is not None and _ec_add_qi(c_hit54, T3_2, T3) is None

    c_hit72 = (Qi(1), Qi(-1, 2), Qi(1), Qi(-2, -1), Qi(0, -1))
    T9 = (Qi(0, -1), Qi(0))
    assert _verify_on_qi(c_hit72, T9)
    cur = T9
    for k in range(2, 9):
        cur = _ec_add_qi(c_hit72, cur, T9)
        assert cur is not None and _verify_on_qi(c_hit72, cur)
    assert _ec_add_qi(c_hit72, cur, T9) is None

    return {
        "missed_curves_rank_ge_1": inf_certs,
        "hit_curves_torsion": [
            {"curve": "E_{5+4i}^HIT", "point": [T3[0].to_str(), T3[1].to_str()], "exact_order": 3},
            {"curve": "E_{7+2i}^HIT", "point": [T9[0].to_str(), T9[1].to_str()], "exact_order": 9},
        ],
    }


# ==============================================================================
# 6. High-Precision K_1-Bessel Bianchi Central L-Value Certifier
# ==============================================================================

def _enumerate_zi_primes(M: int) -> list[tuple[int, tuple[int, int], bool]]:
    primes: list[tuple[int, tuple[int, int], bool]] = [(2, (1, 1), False)]
    bd = math.isqrt(M) + 2
    for q in range(3, bd + 1, 2):
        if q * q <= M and q % 4 == 3 and all(q % d != 0 for d in range(2, math.isqrt(q) + 1)):
            primes.append((q * q, (q, 0), True))
    seen: set[tuple[int, int]] = set()
    for a in range(1, bd + 1):
        for b in range(1, bd + 1):
            n = a * a + b * b
            if n <= 2 or n > M or n % 2 == 0:
                continue
            if all(n % d != 0 for d in range(2, math.isqrt(n) + 1)):
                # Canonicalize split primes by requiring a > 0, b != 0 and taking both (a, b) & (a, -b) with a > b
                if a > b:
                    for pi in ((a, b), (a, -b)):
                        if pi not in seen:
                            seen.add(pi)
                            primes.append((n, pi, False))
    primes.sort(key=lambda x: (x[0], x[1]))
    return primes


def _count_ec_trace_zi_inert(coeffs, q: int) -> int:
    a1, a2, a3, a4, a6 = [((z[0] % q), (z[1] % q)) for z in coeffs]

    def mul2(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % q, (u[0] * v[1] + u[1] * v[0]) % q)

    def add2(u, v):
        return ((u[0] + v[0]) % q, (u[1] + v[1]) % q)

    sqs: dict[tuple[int, int], int] = {}
    for u0 in range(q):
        for u1 in range(q):
            s = mul2((u0, u1), (u0, u1))
            sqs[s] = sqs.get(s, 0) + 1
    cnt = 1
    for x0 in range(q):
        for x1 in range(q):
            x = (x0, x1)
            x2 = mul2(x, x)
            x3 = mul2(x2, x)
            rhs = add2(add2(x3, mul2(a2, x2)), add2(mul2(a4, x), a6))
            b = add2(mul2(a1, x), a3)
            disc = add2(mul2(b, b), ((4 * rhs[0]) % q, (4 * rhs[1]) % q))
            cnt += sqs.get(disc, 0)
    return q * q + 1 - cnt


def _count_ec_trace_zi_split(coeffs, pi: tuple[int, int]) -> int:
    p = pi[0] * pi[0] + pi[1] * pi[1]
    # Solve i_mod^2 == -1 mod p such that pi[0] + pi[1]*i_mod == 0 mod p
    i_mod = (-pi[0] * pow(pi[1] % p, p - 2, p)) % p
    assert (i_mod * i_mod + 1) % p == 0
    a1, a2, a3, a4, a6 = [(z[0] + z[1] * i_mod) % p for z in coeffs]
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        b = (a1 * x + a3) % p
        D = (b * b + 4 * rhs) % p
        if D == 0:
            cnt += 1
        elif pow(D, (p - 1) // 2, p) == 1:
            cnt += 2
    return p + 1 - cnt


def _enumerate_o7_primes(M: int) -> list[tuple[int, tuple[int, int], bool]]:
    primes: list[tuple[int, tuple[int, int], bool]] = [(2, (0, 1), False), (2, (1, -1), False)]
    if M >= 7:
        primes.append((7, (1, -2), False))
    seen: set[tuple[int, int]] = set()
    bd = math.isqrt(M) + 3
    for a in range(-bd, bd + 1):
        if a > 2 and a * a <= M and all(a % d != 0 for d in range(2, math.isqrt(a) + 1)):
            if pow(-7 % a, (a - 1) // 2, a) == a - 1:
                primes.append((a * a, (a, 0), True))
        for b in range(1, bd + 1):
            n = bcp.o7_norm((a, b))
            if n <= 2 or n == 7 or n > M:
                continue
            if all(n % d != 0 for d in range(2, math.isqrt(n) + 1)):
                if (a, b) not in seen:
                    seen.add((a, b))
                    primes.append((n, (a, b), False))
    primes.sort(key=lambda x: (x[0], x[1]))
    return primes


def _count_ec_trace_o7_inert(coeffs, q: int) -> int:
    c1, c2, c3, c4, c6 = [((z[0] % q), (z[1] % q)) for z in coeffs]

    def mul2(u, v):
        return ((u[0] * v[0] - 2 * u[1] * v[1]) % q, (u[0] * v[1] + u[1] * v[0] + u[1] * v[1]) % q)

    def add2(u, v):
        return ((u[0] + v[0]) % q, (u[1] + v[1]) % q)

    sqs: dict[tuple[int, int], int] = {}
    for u0 in range(q):
        for u1 in range(q):
            s = mul2((u0, u1), (u0, u1))
            sqs[s] = sqs.get(s, 0) + 1
    cnt = 1
    for x0 in range(q):
        for x1 in range(q):
            x = (x0, x1)
            x2 = mul2(x, x)
            x3 = mul2(x2, x)
            rhs = add2(add2(x3, mul2(c2, x2)), add2(mul2(c4, x), c6))
            b = add2(mul2(c1, x), c3)
            disc = add2(mul2(b, b), ((4 * rhs[0]) % q, (4 * rhs[1]) % q))
            cnt += sqs.get(disc, 0)
    return q * q + 1 - cnt


def certify_single_bianchi_L1(
    ring: str,
    name: str,
    coeffs: tuple[tuple[int, int], ...],
    bad_dict: dict[tuple[int, int], int],
    cond_norm: int,
    M: int = 800,
) -> dict[str, Any]:
    """Evaluate central L-value L(E/K, 1) and root number eps in {+1, -1} using
    the exact degree-4 incomplete Mellin K1-Bessel series across t in {1.0, 1.3, 1.7}.
    """
    if ring == "zi":
        D_abs = 4.0
        primes = _enumerate_zi_primes(M)
        ap_fn = lambda pi, is_in: _count_ec_trace_zi_inert(coeffs, pi[0]) if is_in else _count_ec_trace_zi_split(coeffs, pi)
    elif ring == "o7":
        D_abs = 7.0
        primes = _enumerate_o7_primes(M)
        ap_fn = lambda pi, is_in: _count_ec_trace_o7_inert(coeffs, pi[0]) if is_in else bcp.count_ec_trace_o7_general(*coeffs, pi)
    else:
        raise ValueError(f"Unsupported ring {ring}")

    c = [0] * (M + 1)
    c[1] = 1
    for Np, pi, is_in in primes:
        if pi in bad_dict:
            ap, is_bad = bad_dict[pi], True
        else:
            ap, is_bad = ap_fn(pi, is_in), False
        ep = [(1, 1)]
        pk = Np
        prev, cur = 1, ap
        while pk <= M:
            if cur:
                ep.append((pk, cur))
            nxt = ap * cur - (0 if is_bad else Np * prev)
            prev, cur = cur, nxt
            pk *= Np
        if len(ep) == 1:
            continue
        nc = [0] * (M + 1)
        for pk, ev in ep:
            lim = M // pk
            for m in range(1, lim + 1):
                if c[m]:
                    nc[m * pk] += c[m] * ev
        c = nc

    c_arr = np.array(c, dtype=np.float64)
    ns = np.arange(1, M + 1, dtype=np.float64)
    sq_ns = np.sqrt(ns)
    base = 4.0 * math.pi / (math.sqrt(D_abs) * (float(cond_norm) ** 0.25))
    ts = [1.0, 1.3, 1.7]

    def eval_s(t: float) -> float:
        z = base * sq_ns * math.sqrt(t)
        w = np.zeros(M + 1, dtype=np.float64)
        mask = z < 40.0
        w[1:][mask] = (z[mask] * kn(1, z[mask])) / ns[mask]
        return float(np.dot(c_arr, w))

    vp = [eval_s(t) + eval_s(1.0 / t) for t in ts]
    vm = [eval_s(t) - eval_s(1.0 / t) for t in ts]
    sp_p = max(vp) - min(vp)
    sp_m = max(vm) - min(vm)
    if sp_p < sp_m:
        eps, val, spread = 1, vp[0], sp_p
    else:
        eps, val, spread = -1, 0.0, sp_m
    assert spread < 1e-10, f"Functional equation failed for {name}: spread={spread}"
    return {
        "name": name,
        "ring": ring,
        "conductor_norm": cond_norm,
        "root_number_eps": eps,
        "L_E_K_1": round(val, 12),
        "fe_spread": float(f"{spread:.3e}"),
        "M_terms": M,
    }


def bianchi_curve_specs() -> list:
    """Curve coefficients, bad-prime traces and proposed conductor norms."""
    return [
        # Z[i] HIT (5 curves)
        ("zi", "24a1 [Z[i] 3, V3*sgn, HIT 3/3]", ((0,0),(-1,0),(0,0),(-4,0),(4,0)), {(1,1): 0, (3,0): 1}, 72),
        ("zi", "E_{4+i} [Z[i] 4+i, sgn+V3, HIT 4/4]", ((0,0),(-1,2),(0,0),(-1,0),(0,0)), {(1,1): 0, (4,1): 1}, 272),
        ("zi", "E_{5+4i}^HIT [Z[i] 5+4i, sgn+V3, HIT 4/4]", ((0,0),(-6,4),(0,0),(5,4),(0,0)), {(1,1): 0, (5,4): -1}, 164),
        ("zi", "56a1 [Z[i] 7, V3*sgn-B, HIT 3/3]", ((0,0),(0,0),(0,0),(1,0),(-2,0)), {(1,1): 0, (7,0): 1}, 392),
        ("zi", "E_{7+2i}^HIT [Z[i] 7+2i, V2+V3, HIT 5/5]", ((1,0),(-1,2),(1,0),(-2,-1),(0,-1)), {(1,1): 1, (7,2): -1}, 106),
        # Z[i] MISSED symmetry-allowed V3*sgn (3 curves -> ALL rank >= 1, eps = -1, L = 0!)
        ("zi", "E_{5+4i}^MISSED [Z[i] 5+4i, V3*sgn, MISSED 0/3]", ((1,1),(-3,-2),(0,0),(2,4),(0,-2)), {(1,1): 0, (5,4): 1}, 656),
        ("zi", "56b1 [Z[i] 7, V3*sgn-A, MISSED 0/3]", ((0,0),(-1,0),(0,0),(0,0),(-4,0)), {(1,1): 0, (7,0): 1}, 392),
        ("zi", "E_{7+2i}^MISSED [Z[i] 7+2i, V3*sgn, MISSED 0/3]", ((1,1),(0,2),(1,1),(-1,0),(0,0)), {(1,1): 0, (7,2): 1}, 848),
        # Z[i] MISSED local (1+i) Steinberg dichotomy (1 curve)
        ("zi", "14a1 [Z[i] 7, V2+V3, MISSED 0/5, a_{1+i}=-1]", ((1,0),(0,0),(1,0),(4,0),(-6,0)), {(1,1): -1, (7,0): 1}, 98),
        # O_{-7} HIT (3 curves)
        ("o7", "14a1 [O_{-7} 1-2t, stdxstd, HIT 4/4]", ((1,0),(0,0),(1,0),(4,0),(-6,0)), {(0,1): -1, (1,-1): -1, (1,-2): 1}, 28),
        ("o7", "E_{1+2t}^(1) [O_{-7} 1+2t, stdxstd, HIT 4/4]", ((1,0),(1,-1),(0,0),(1,0),(1,0)), {(0,1): -1, (1,-1): 1, (1,2): -1}, 44),
        ("o7", "E_{1+2t}^(2) [O_{-7} 1+2t, sgnxstd, HIT 2/2]", ((0,1),(0,0),(0,1),(0,-1),(1,-1)), {(0,1): 0, (1,-1): -1, (1,2): -1}, 88),
    ]


def certify_all_bianchi_central_L_values(M: int = 800) -> list[dict[str, Any]]:
    """Floating-point diagnostics, separate from the conditional interval proof."""
    return [certify_single_bianchi_L1(ring, nm, c, bd, Nc, M=M)
            for ring, nm, c, bd, Nc in bianchi_curve_specs()]
