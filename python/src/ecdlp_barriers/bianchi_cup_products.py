"""Integral Sczech cup products, direct Hecke operators and Massey products.

Schreier presentations for the discriminants -4, -3 and -7 give characters,
peripheral words and relator cycles. The integer period module computes exact
ranks and Smith factors. Detecting cycles also serve as coordinates for the
Hecke action on the stable spans specified in Paper 04.
"""
from __future__ import annotations

import math
from functools import cache
from collections import Counter, deque
from fractions import Fraction

from .arithmetic import eisenstein_mul, eisenstein_norm
from .bianchi_knots import (
    BR_A,
    BR_B,
    BR_C,
    E_I,
    E_S,
    E_T1,
    E_TW,
    EMat,
    G_I,
    GInt,
    GMat,
    _IDX8,
    _accum_sczech_e4,
    borromean_rings_linking_numbers,
    emat_inv,
    emat_key12,
    emat_mul,
    emat_vec,
    factor_sl2_zi,
    gauss_add,
    gauss_canon8,
    gauss_conj,
    gauss_egcd,
    gauss_mul,
    gauss_neg,
    gauss_norm,
    gauss_sub,
    gmat_inv,
    gmat_mod8,
    gmat_mul,
)
from .reciprocity import eval_j_neg3_euclidean
from .universal_sczech import (
    F2_TAB_E7,
    G2_TAB_E7,
    O7_I,
    O7_S,
    O7_T1,
    O7_TTAU,
    O7Int,
    O7Mat,
    WP_TAB_E7,
    ZZ_TAB_E7,
    _ADD8_E7,
    _IDX8_E7,
    _MUL8_E7,
    _NEG8_E7,
    factor_sl2_o7_with_divisions,
    m7_inv,
    m7_mod8,
    m7_mul,
    o7_add,
    o7_canon8,
    o7_conj,
    o7_egcd,
    o7_mul,
    o7_neg,
    o7_norm,
    o7_sub,
)

EInt = tuple[int, int]

# =============================================================================
# 1. Exact Sparse Modular & Exact Rational Linear Algebra Primitives
# =============================================================================

_P1 = 1000003
_P2 = 1000033


def sparse_rref_mod(rows: list[dict[int, int]], p: int) -> dict[int, dict[int, int]]:
    """Sparse Gaussian elimination mod prime p. Returns pivot_col -> monic row dict."""
    pivots: dict[int, dict[int, int]] = {}
    for row in rows:
        cur = {c: v % p for c, v in row.items() if v % p != 0}
        while cur:
            col = min(cur.keys())
            if col in pivots:
                f = cur[col]
                prow = pivots[col]
                for c2, v2 in prow.items():
                    nv = (cur.get(c2, 0) - f * v2) % p
                    if nv == 0:
                        cur.pop(c2, None)
                    else:
                        cur[c2] = nv
            else:
                inv = pow(cur[col], p - 2, p)
                pivots[col] = {c2: (v2 * inv) % p for c2, v2 in cur.items()}
                break
    return pivots


def exact_det_and_solve(
    m_pair: list[list[int]], m_rhs: list[list[int]]
) -> tuple[Fraction, list[list[Fraction]]]:
    """Compute exact det(m_pair) over Q and solve X * m_pair = m_rhs over exact Q."""
    n = len(m_pair)
    aug = [
        [Fraction(m_pair[r][c]) for r in range(n)]
        + [Fraction(m_rhs[p][c]) for p in range(n)]
        for c in range(n)
    ]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError(f"Pairing matrix is singular over Q at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][k] - f * aug[col][k] for k in range(2 * n)]
    x_mat = [[aug[r][n + p] for r in range(n)] for p in range(n)]
    return det, x_mat


def charpoly_exact(mat: list[list[Fraction]]) -> list[Fraction]:
    """Exact monic characteristic polynomial det(xI - mat) over Q via Faddeev-LeVerrier."""
    n = len(mat)
    coeffs = [Fraction(1)]
    m_cur = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            m_cur = [row[:] for row in mat]
        else:
            b_mat = [row[:] for row in m_cur]
            ck1 = coeffs[-1]
            for i in range(n):
                b_mat[i][i] += ck1
            m_cur = [
                [sum(mat[i][t] * b_mat[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)
            ]
        tr = sum(m_cur[i][i] for i in range(n))
        coeffs.append(-tr / k)
    return coeffs


def factor_int_roots(poly: list[Fraction], bound: int = 50) -> tuple[dict[int, int], list[Fraction]]:
    """Factor out all integer roots in [-bound, bound] from a monic polynomial over Q."""
    p = list(poly)
    roots: dict[int, int] = {}
    for r in range(-bound, bound + 1):
        while len(p) > 1:
            q = [p[0]]
            for c in p[1:]:
                q.append(q[-1] * r + c)
            if q[-1] == 0:
                roots[r] = roots.get(r, 0) + 1
                p = q[:-1]
            else:
                break
    return roots, p


def _hnf_2d_lattice(bvecs: list[tuple[int, int]], expected_det: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Compute canonical 2D HNF Z-basis ((gx, 0), (cx mod gx, cy)) of a rank-2 sublattice of Z^2."""
    cx, cy = 0, 0
    for bx, by in bvecs:
        if by == 0:
            continue
        if cy == 0:
            cx, cy = (bx, by) if by > 0 else (-bx, -by)
        else:
            x1, y1 = cx, cy
            x2, y2 = (bx, by) if by > 0 else (-bx, -by)
            while y2 != 0:
                q = y1 // y2
                x1, y1, x2, y2 = x2, y2, x1 - q * x2, y1 - q * y2
            cx, cy = x1, y1
    if cy <= 0:
        raise ValueError("Degenerate parabolic cusp lattice (cy <= 0)")
    gx = 0
    for bx, by in bvecs:
        gx = math.gcd(gx, abs(bx - (by // cy) * cx))
    if gx * cy != expected_det:
        raise AssertionError(f"Cusp lattice determinant mismatch: {gx}*{cy} != {expected_det}")
    return (gx, 0), (cx % gx, cy)


def evaluate_cup_ranks_and_exact_cycles(
    n_gens: int,
    relators: list[tuple[tuple[int, int], ...]],
    eis_vecs: list[list[int]],
    tori: list[tuple[list[tuple[int, int]], list[tuple[int, int]]]],
    *,
    extract_z_cycles: bool = True,
) -> dict:
    """Compute rational ranks and integral lattices, with optional detecting cycles.

    The modular eliminations choose small witnesses. Integer elimination on
    all the relators separately proves the upper and lower bounds.
    """
    from .bianchi_cup_lattices import integral_cup_lattices

    n_rels = len(relators)
    n_e = len(eis_vecs)
    pairs = [(i, j) for i in range(n_e) for j in range(i + 1, n_e)]

    # 1. Ordinary cup periods on the cusp tori.
    torus_vals = [
        (
            [sum(sgn * eis_vecs[k][gid] for gid, sgn in w1) for k in range(n_e)],
            [sum(sgn * eis_vecs[k][gid] for gid, sgn in w2) for k in range(n_e)],
        )
        for w1, w2 in tori
    ]
    boundary_rows = [
        [u[a] * v[b] - u[b] * v[a] for u, v in torus_vals] for a, b in pairs
    ]
    if any(sum(row) for row in boundary_rows):
        raise AssertionError("Boundary periods do not sum to zero")

    # 2. Boundary matrix d_2 (rows = generators, cols = relators) & relator cups
    rel_rows: list[dict[int, int]] = []
    for rel in relators:
        d: dict[int, int] = {}
        for gid, sgn in rel:
            nv = d.get(gid, 0) + sgn
            if nv == 0:
                d.pop(gid, None)
            else:
                d[gid] = nv
        rel_rows.append(d)
    gen_rows: list[dict[int, int]] = [{} for _ in range(n_gens)]
    for r_idx, d in enumerate(rel_rows):
        for g_idx, coeff in d.items():
            gen_rows[g_idx][r_idx] = coeff

    cup_on_rels = [[0] * n_rels for _ in range(len(pairs))]
    for r_idx, rel in enumerate(relators):
        pref = [0] * n_e
        vals_t = [0] * n_e
        acc = [0] * len(pairs)
        for gid, sgn in rel:
            for k in range(n_e):
                vals_t[k] = sgn * eis_vecs[k][gid]
            for pi, (a, b) in enumerate(pairs):
                acc[pi] += pref[a] * vals_t[b] - pref[b] * vals_t[a]
            for k in range(n_e):
                pref[k] += vals_t[k]
        if any(pref):
            raise AssertionError("A degree-one character failed a relator")
        for pi in range(len(pairs)):
            cup_on_rels[pi][r_idx] = acc[pi]

    lattices = integral_cup_lattices(n_gens, rel_rows, eis_vecs, cup_on_rels, boundary_rows)
    exact = lattices["chosen_characters"]
    rk_bdry = len(exact["boundary"])
    piv1 = sparse_rref_mod(gen_rows, _P1)
    rk_d2 = len(piv1)
    if rk_d2 != lattices["relator_rank"]:
        raise AssertionError("Modular reduction changed the relator rank")
    b1 = n_gens - lattices["relator_rank"]

    piv_c1 = dict(piv1)
    indep_pair_indices: list[int] = []
    for pi in range(len(pairs)):
        cur = {r: v % _P1 for r, v in enumerate(cup_on_rels[pi]) if v % _P1 != 0}
        while cur:
            col = min(cur.keys())
            if col in piv_c1:
                f = cur[col]
                prow = piv_c1[col]
                for c2, v2 in prow.items():
                    nv = (cur.get(c2, 0) - f * v2) % _P1
                    if nv == 0:
                        cur.pop(c2, None)
                    else:
                        cur[c2] = nv
            else:
                inv = pow(cur[col], _P1 - 2, _P1)
                piv_c1[col] = {c2: (v2 * inv) % _P1 for c2, v2 in cur.items()}
                indep_pair_indices.append(pi)
                break

    cup_piv_cols = [c for c in piv_c1 if c not in piv1]
    piv2 = sparse_rref_mod(gen_rows, _P2)
    if len(piv2) != rk_d2:
        raise AssertionError(f"rk(d_2) mismatch mod P1 vs P2: {rk_d2} vs {len(piv2)}")
    piv_c2 = dict(piv2)
    rk_p2 = 0
    for pi in indep_pair_indices:
        cur = {r: v % _P2 for r, v in enumerate(cup_on_rels[pi]) if v % _P2 != 0}
        while cur:
            col = min(cur.keys())
            if col in piv_c2:
                f = cur[col]
                prow = piv_c2[col]
                for c2, v2 in prow.items():
                    nv = (cur.get(c2, 0) - f * v2) % _P2
                    if nv == 0:
                        cur.pop(c2, None)
                    else:
                        cur[c2] = nv
            else:
                inv = pow(cur[col], _P2 - 2, _P2)
                piv_c2[col] = {c2: (v2 * inv) % _P2 for c2, v2 in cur.items()}
                rk_p2 += 1
                break
    if rk_p2 != len(indep_pair_indices):
        raise AssertionError(f"Cup rank mismatch mod P1 vs P2: {len(indep_pair_indices)} vs {rk_p2}")

    if len(indep_pair_indices) != len(exact["total"]):
        raise AssertionError("Modular reduction changed the cup rank")
    result: dict = {
        "period_basis": lattices.pop("period_basis"),
        "lattices": lattices,
        "boundary_rows": boundary_rows,
        "b1": b1,
        "rk_bdry": rk_bdry,
        "rk_total": len(indep_pair_indices),
        "cusp_hit": len(indep_pair_indices) - rk_bdry,
        "pairs": pairs,
        "indep_pair_indices": indep_pair_indices,
    }

    if not extract_z_cycles:
        return result

    # 3. Reconstruct detecting cycles by CRT, then check their boundaries over Z.
    def solve_cycles(piv_g: dict[int, dict[int, int]], cols: list[int], p: int) -> list[dict[int, int]]:
        spivs = sorted(piv_g.keys(), reverse=True)
        sols = []
        for rf in cols:
            x = {rf: 1}
            for pc in spivs:
                row = piv_g[pc]
                s = 0
                for c2, v2 in row.items():
                    if c2 != pc and c2 in x:
                        s = (s + v2 * x[c2]) % p
                if s != 0:
                    x[pc] = (p - s) % p
            sols.append(x)
        return sols

    sols1 = solve_cycles(piv1, cup_piv_cols, _P1)
    sols2 = solve_cycles(piv2, cup_piv_cols, _P2)
    m_crt = _P1 * _P2
    inv_p1 = pow(_P1, _P2 - 2, _P2)

    def recon(a1: int, a2: int) -> Fraction:
        x = a1 + _P1 * (((a2 - a1) * inv_p1) % _P2)
        r0, r1, t0, t1 = m_crt, x, 0, 1
        while r1 > 700000:
            q = r0 // r1
            r0, r1, t0, t1 = r1, r0 - q * r1, t1, t0 - q * t1
        if t1 < 0:
            r1, t1 = -r1, -t1
        return Fraction(r1, t1)

    z_cycles: list[dict[int, int]] = []
    for s1, s2 in zip(sols1, sols2):
        keys = set(s1.keys()) | set(s2.keys())
        fc: dict[int, Fraction] = {}
        ld = 1
        for k in keys:
            fr = recon(s1.get(k, 0), s2.get(k, 0))
            if fr != 0:
                fc[k] = fr
                ld = math.lcm(ld, fr.denominator)
        ic = {k: int(v * ld) for k, v in fc.items()}
        g = 0
        for v in ic.values():
            g = math.gcd(g, abs(v))
        if g > 1:
            ic = {k: v // g for k, v in ic.items()}
        # Rational reconstruction only proposes the cycle.
        bdry: dict[int, int] = {}
        for r_idx, coeff in ic.items():
            for gid, mult in rel_rows[r_idx].items():
                nv = bdry.get(gid, 0) + coeff * mult
                if nv == 0:
                    bdry.pop(gid, None)
                else:
                    bdry[gid] = nv
        if bdry:
            raise AssertionError(f"Exact Z 2-cycle boundary certification failed ({len(bdry)} nonzeros)")
        z_cycles.append(ic)

    m_pair = [
        [sum(coeff * cup_on_rels[pi][r_idx] for r_idx, coeff in zc.items()) for zc in z_cycles]
        for pi in indep_pair_indices
    ]
    det_q, _ = exact_det_and_solve(m_pair, m_pair)
    if det_q == 0 or det_q.denominator != 1:
        raise AssertionError(f"Unexpected Q pairing determinant: {det_q}")
    result["z_cycles"] = z_cycles
    result["m_pair"] = m_pair
    result["exact_det"] = int(det_q.numerator)
    result["exact_det_bitlen"] = abs(int(det_q.numerator)).bit_length()
    return result


# =============================================================================
# 2. Z[i] (D = -4): Fine Presentation, Orbit-Averaged Sczech & Direct H^2 Hecke
# =============================================================================

G_A: GMat = (((1, 0), (1, 0)), ((0, 0), (1, 0)))
G_U: GMat = (((1, 0), (0, 1)), ((0, 0), (1, 0)))
G_B: GMat = (((0, 0), (-1, 0)), ((1, 0), (0, 0)))
G_L: GMat = (((0, 1), (0, 0)), ((0, 0), (0, -1)))
_G_GENS = (G_A, G_U, G_B, G_L)
_G_INVS = tuple(gmat_inv(m) for m in _G_GENS)

FINE_ZI_RELATORS: tuple[tuple[tuple[int, int], ...], ...] = (
    ((2, 1), (2, 1)),
    ((3, 1), (3, 1)),
    ((2, 1), (3, 1), (2, 1), (3, 1)),
    ((0, 1), (2, 1), (0, 1), (2, 1), (0, 1), (2, 1)),
    ((0, 1), (3, 1), (0, 1), (3, 1)),
    ((1, 1), (3, 1), (1, 1), (3, 1)),
    ((0, 1), (1, 1), (0, -1), (1, -1)),
    ((1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)),
)


def gauss_mod_ideal(z: GInt, pi: GInt) -> GInt:
    n = gauss_norm(pi)
    num = gauss_mul(z, gauss_conj(pi))
    return gauss_sub(z, gauss_mul((num[0] // n, num[1] // n), pi))


def gauss_div_exact(z: GInt, d: GInt) -> GInt:
    num = gauss_mul(z, gauss_conj(d))
    nd = gauss_norm(d)
    if num[0] % nd != 0 or num[1] % nd != 0:
        raise ValueError(f"{z} is not divisible by {d} in Z[i]")
    return (num[0] // nd, num[1] // nd)


def gauss_inv_mod(z: GInt, pi: GInt) -> GInt:
    g, x, _ = gauss_egcd(z, pi)
    if gauss_norm(g) != 1:
        raise ValueError(f"{z} is not invertible mod {pi} in Z[i]")
    return gauss_mod_ideal(gauss_mul(x, gauss_conj(g)), pi)


def _gauss_p1_row(c: GInt, d: GInt, pi: GInt) -> tuple[GInt, GInt]:
    c0, d0 = gauss_mod_ideal(c, pi), gauss_mod_ideal(d, pi)
    if c0 == (0, 0):
        return ((0, 0), (1, 0))
    if d0 == (0, 0):
        return ((1, 0), (0, 0))
    g, x, _ = gauss_egcd(c0, pi)
    if gauss_norm(g) == 1:
        return ((1, 0), gauss_mod_ideal(gauss_mul(d0, gauss_mul(x, gauss_conj(g))), pi))
    g2, x2, _ = gauss_egcd(d0, pi)
    if gauss_norm(g2) != 1:
        raise ValueError(f"Non-coprime row ({c}, {d}) mod prime {pi} in Z[i]")
    return (gauss_mod_ideal(gauss_mul(c0, gauss_mul(x2, gauss_conj(g2))), pi), (1, 0))


def _gauss_mod2_key(m: GMat) -> tuple[int, ...]:
    return (
        m[0][0][0] & 1, m[0][0][1] & 1,
        m[0][1][0] & 1, m[0][1][1] & 1,
        m[1][0][0] & 1, m[1][0][1] & 1,
        m[1][1][0] & 1, m[1][1][1] & 1,
    )


def build_zi_bianchi_complex(level_n: GInt | None) -> dict:
    """Build exact torsion-free Schreier 2-complex and cusp tori for
    Gamma = (Gamma(2) cap Gamma_0(level_n)) / {+/-I} < PSL_2(Z[i]) (odd prime level_n).
    """
    def kfn(m: GMat):
        if level_n is None:
            return _gauss_mod2_key(m)
        return (_gauss_mod2_key(m), _gauss_p1_row(m[1][0], m[1][1], level_n))

    cosets = [G_I]
    k2i = {kfn(G_I): 0}
    q = deque([0])
    act: dict[tuple[int, int, int], int] = {}
    tree: set[tuple[int, int, int]] = set()
    while q:
        ci = q.popleft()
        rep = cosets[ci]
        for gi in range(4):
            for sgn, gm in ((1, _G_GENS[gi]), (-1, _G_INVS[gi])):
                nxt = gmat_mul(rep, gm)
                nk = kfn(nxt)
                if nk not in k2i:
                    ni = len(cosets)
                    k2i[nk] = ni
                    cosets.append(nxt)
                    q.append(ni)
                    tree.add((ci, gi, sgn))
                    tree.add((ni, gi, -sgn))
                act[(ci, gi, sgn)] = k2i[nk]
    idx = len(cosets)

    # Verify torsion-freeness (0 fixed points for all 7 Fine torsion words!)
    for word in (
        ((2, 1),),
        ((3, 1),),
        ((2, 1), (3, 1)),
        ((0, 1), (2, 1)),
        ((0, 1), (3, 1)),
        ((1, 1), (3, 1)),
        ((1, 1), (2, 1), (3, 1)),
    ):
        for ci in range(idx):
            cur = ci
            for gi, sgn in word:
                cur = act[(cur, gi, sgn)]
            if cur == ci:
                raise AssertionError(f"Unexpected torsion fixed point on Gamma(2) cap Gamma_0({level_n})")

    # Cusp orbits under <A, U, L>
    seen_c: set[int] = set()
    orbs: list[list[int]] = []
    for ci in range(idx):
        if ci not in seen_c:
            orb = []
            qq = deque([ci])
            seen_c.add(ci)
            while qq:
                u = qq.popleft()
                orb.append(u)
                for gi in (0, 1, 3):
                    for sgn in (1, -1):
                        v = act[(u, gi, sgn)]
                        if v not in seen_c:
                            seen_c.add(v)
                            qq.append(v)
            orbs.append(orb)

    gens: list[GMat] = []
    e2g: dict[tuple[int, int, int], tuple[int, int] | None] = {}
    gen_edges: list[tuple[int, int]] = []
    for ci in range(idx):
        for gi in range(4):
            if (ci, gi, 1) in tree:
                e2g[(ci, gi, 1)] = None
                e2g[(act[(ci, gi, 1)], gi, -1)] = None
            else:
                ni = act[(ci, gi, 1)]
                gid = len(gens)
                gens.append(gmat_mul(gmat_mul(cosets[ci], _G_GENS[gi]), gmat_inv(cosets[ni])))
                e2g[(ci, gi, 1)] = (gid, 1)
                e2g[(ni, gi, -1)] = (gid, -1)
                gen_edges.append((ci, gi))

    rels: list[tuple[tuple[int, int], ...]] = []
    for ci in range(idx):
        for rel in FINE_ZI_RELATORS:
            cur = ci
            word = []
            for gi, sgn in rel:
                eg = e2g[(cur, gi, sgn)]
                if eg is not None:
                    word.append(eg)
                cur = act[(cur, gi, sgn)]
            if cur != ci:
                raise AssertionError("Relator failed to close")
            red: list[tuple[int, int]] = []
            for gid, sgn in word:
                if red and red[-1][0] == gid and red[-1][1] == -sgn:
                    red.pop()
                else:
                    red.append((gid, sgn))
            if red:
                rels.append(tuple(red))

    tori: list[tuple[list[tuple[int, int]], list[tuple[int, int]]]] = []
    for orb in orbs:
        ci = orb[0]
        pos = {ci: (0, 0)}
        qq = deque([ci])
        bvecs: list[tuple[int, int]] = []
        while qq:
            u = qq.popleft()
            x, y = pos[u]
            for gi, dx, dy in ((0, 1, 0), (1, 0, 1)):
                v = act[(u, gi, 1)]
                if v not in pos:
                    pos[v] = (x + dx, y + dy)
                    qq.append(v)
                else:
                    vx, vy = pos[v]
                    bv = (x + dx - vx, y + dy - vy)
                    if bv != (0, 0):
                        bvecs.append(bv)
        v1, v2 = _hnf_2d_lattice(bvecs, len(pos))

        def _trace(dx: int, dy: int, start: int = ci) -> list[tuple[int, int]]:
            cur = start
            w: list[tuple[int, int]] = []
            for _ in range(abs(dx)):
                sgn = 1 if dx > 0 else -1
                eg = e2g[(cur, 0, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 0, sgn)]
            for _ in range(abs(dy)):
                sgn = 1 if dy > 0 else -1
                eg = e2g[(cur, 1, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 1, sgn)]
            if cur != start:
                raise AssertionError("Parabolic torus loop failed to close")
            return w

        tori.append((_trace(*v1), _trace(*v2)))

    return {
        "level_n": level_n,
        "index": idx,
        "cosets": cosets,
        "k2i": k2i,
        "kfn": kfn,
        "act": act,
        "tree": tree,
        "e2g": e2g,
        "gen_edges": gen_edges,
        "cusps": len(orbs),
        "gens": gens,
        "rels": rels,
        "tori": tori,
    }


def build_zi_orbit_averaged_sczech_basis(cx: dict) -> tuple[list[list[int]], object, list[int]]:
    """Evaluate six base characters and their Atkin-Lehner pullbacks.
    Returns (all_vecs, eval_12_fast, orbit_sizes).
    """
    gens: list[GMat] = cx["gens"]
    rels = cx["rels"]
    level_n: GInt = cx["level_n"]

    g2_gens = (
        (((1, 0), (2, 0)), ((0, 0), (1, 0))),
        (((1, 0), (0, 2)), ((0, 0), (1, 0))),
        (((1, 0), (0, 0)), ((2, 0), (1, 0))),
        (((1, 0), (0, 0)), ((0, 2), (1, 0))),
        (((-1, 0), (0, 0)), ((0, 0), (-1, 0))),
    )
    all_pts = sorted(
        {
            (gauss_canon8((u, v)), gauss_canon8((u2, v2)))
            for u in range(4) for v in range(2) for u2 in range(4) for v2 in range(2)
        }
    )
    seen: set[tuple[GInt, GInt]] = set()
    orbits: list[tuple[tuple[int, int], ...]] = []
    for pt in all_pts:
        if pt in seen:
            continue
        orb: list[tuple[int, int]] = []
        q = deque([pt])
        seen.add(pt)
        while q:
            a0, c0 = q.popleft()
            orb.append((_IDX8[a0], _IDX8[c0]))
            for g in g2_gens:
                na = gauss_canon8(gauss_add(gauss_mul(g[0][0], a0), gauss_mul(g[0][1], c0)))
                nc = gauss_canon8(gauss_add(gauss_mul(g[1][0], a0), gauss_mul(g[1][1], c0)))
                if (na, nc) not in seen:
                    seen.add((na, nc))
                    q.append((na, nc))
        orbits.append(tuple(orb))

    gen_facts = [factor_sl2_zi(m) for m in gens]
    base_specs: list[tuple[tuple[tuple[int, int], ...], int, int]] = []
    base_vecs: list[list[int]] = []
    for orb in orbits:
        if len(base_specs) == 6:
            break
        raw = []
        for gf in gen_facts:
            tr, ti = 0, 0
            for ia, ic in orb:
                vr, vi = _accum_sczech_e4(gf, ia, ic)
                tr += vr
                ti += vi
            raw.append((tr, ti))
        for comp in (0, 1):
            if len(base_specs) == 6:
                break
            v = [z[comp] for z in raw]
            g = 0
            for x in v:
                g = math.gcd(g, abs(x))
            if g == 0:
                continue
            v = [x // g for x in v]
            if any(sum(sgn * v[gid] for gid, sgn in rel) != 0 for rel in rels):
                continue
            test_rows = [{c: val % _P1 for c, val in enumerate(row) if val % _P1} for row in base_vecs + [v]]
            if len(sparse_rref_mod(test_rows, _P1)) > len(base_vecs):
                base_vecs.append(v)
                base_specs.append((orb, comp, g))
    if len(base_specs) != 6:
        raise AssertionError(f"Expected 6 Z[i] orbit-averaged Eisenstein homs, found {len(base_specs)}")

    def al_g(m: GMat) -> GMat:
        a, b = m[0]
        c, d = m[1]
        return ((d, gauss_neg(gauss_div_exact(c, level_n))), (gauss_neg(gauss_mul(level_n, b)), a))

    al_facts = [factor_sl2_zi(al_g(m)) for m in gens]
    all_vecs = list(base_vecs)
    for orb, comp, g in base_specs:
        v_al = []
        for gf in al_facts:
            tr, ti = 0, 0
            for ia, ic in orb:
                vr, vi = _accum_sczech_e4(gf, ia, ic)
                tr += vr
                ti += vi
            val = tr if comp == 0 else ti
            if val % g != 0:
                raise AssertionError(f"AL gcd divisibility failed: {val} % {g}")
            v_al.append(val // g)
        if any(sum(sgn * v_al[gid] for gid, sgn in rel) != 0 for rel in rels):
            raise AssertionError("Atkin-Lehner homomorphism relator check failed")
        all_vecs.append(v_al)

    unique_orbs: list[tuple[tuple[int, int], ...]] = []
    orb_to_idx: dict[tuple[tuple[int, int], ...], int] = {}
    for orb, _, _ in base_specs:
        if orb not in orb_to_idx:
            orb_to_idx[orb] = len(unique_orbs)
            unique_orbs.append(orb)

    if any(
        _zi_weighted_base_values(g) != [256*x for x in col] for g, col in zip(gens, zip(*base_vecs))
    ):
        raise AssertionError("Unexpected Gaussian coordinates")

    def eval_12_fast(m: GMat) -> list[int]:
        gf = factor_sl2_zi(m)
        gf_al = factor_sl2_zi(al_g(m))
        vb, va = [], []
        for orb in unique_orbs:
            br, bi, ar, ai = 0, 0, 0, 0
            for ia, ic in orb:
                r1, i1 = _accum_sczech_e4(gf, ia, ic)
                br += r1
                bi += i1
                r2, i2 = _accum_sczech_e4(gf_al, ia, ic)
                ar += r2
                ai += i2
            vb.append((br, bi))
            va.append((ar, ai))
        out = [_checked_division(vb[orb_to_idx[orb]][comp], g) for orb, comp, g in base_specs]
        out.extend(_checked_division(va[orb_to_idx[orb]][comp], g) for orb, comp, g in base_specs)
        return out

    return all_vecs, eval_12_fast, [len(o) for o in unique_orbs]


def _hecke_cup_pairings(
    cx, pi, evaluate, cup_data, *, norm, mod, div, inv, mul, sub, matmul, mod2_key
):
    """Transport the bar chains of the detecting cycles and pair with the selected cups."""
    q = norm(pi)
    if (pi[0] % 2, pi[1] % 2) != (1, 0) or q <= 1:
        raise ValueError("Choose a nonunit prime generator congruent to 1 modulo 2")
    if mod(cx["level_n"], pi) == (0, 0):
        raise ValueError("The Hecke prime must be coprime to the level")

    # The finite cosets have distinct slopes 2r mod pi. The last has slope infinity.
    residues = {(0, 0)}
    queue = deque(residues)
    while queue:
        a, b = queue.popleft()
        for r in (mod((a + 1, b), pi), mod((a, b + 1), pi)):
            if r not in residues:
                residues.add(r)
                queue.append(r)
    alphas = [(((1, 0), (2 * a, 2 * b)), ((0, 0), pi)) for a, b in sorted(residues)]
    slopes = {mod(m[0][1], pi): j for j, m in enumerate(alphas)}
    if len(slopes) != q:
        raise AssertionError("Incomplete Hecke residue system")
    alphas.append(((pi, (0, 0)), ((0, 0), (1, 0))))

    rels = cx["rels"]
    cycles = cup_data["z_cycles"]
    active_rels = {r for z in cycles for r in z}
    active_gens = {g for r in active_rels for g, _ in rels[r]}
    pairs = [cup_data["pairs"][i] for i in cup_data["indep_pair_indices"]]
    n_chars = max(j for _, j in cup_data["pairs"]) + 1
    next_coset = {}
    prev_coset = {}
    periods = {}
    # Distinct Schreier edges can give exactly the same group element.
    period_cache = {}
    for gid in active_gens:
        image = []
        inverse = [None] * (q + 1)
        for j, alpha in enumerate(alphas):
            m = matmul(alpha, cx["gens"][gid])
            (u, v), (w, z) = m
            um, wm = mod(u, pi), mod(w, pi)
            if um == wm == (0, 0):
                jp = q
                h = ((div(u, pi), v), (div(w, pi), z))
            else:
                slope = mul(v, inv(um, pi)) if um != (0, 0) else mul(z, inv(wm, pi))
                jp = slopes[mod(slope, pi)]
                t = alphas[jp][0][1]
                h = ((u, div(sub(v, mul(t, u)), pi)), (w, div(sub(z, mul(t, w)), pi)))
            if (
                matmul(h, alphas[jp]) != m
                or mod2_key(h) != (1, 0, 0, 0, 0, 0, 1, 0)
                or mod(h[1][0], cx["level_n"]) != (0, 0)
            ):
                raise AssertionError("Invalid Hecke factor or level congruence")
            if inverse[jp] is not None:
                raise AssertionError("Hecke cosets do not form a permutation")
            image.append(jp)
            inverse[jp] = j
            if h not in period_cache:
                period_cache[h] = evaluate(h)
            periods[gid, j] = period_cache[h]
        next_coset[gid] = image
        prev_coset[gid] = inverse

    transformed = {}
    for r in active_rels:
        acc = [0] * len(pairs)
        for start in range(q + 1):
            j = start
            pref = [0] * n_chars
            for gid, sign in rels[r]:
                # For a negative letter traverse the positive edge backwards.
                if sign == 1:
                    vals = periods[gid, j]
                    j = next_coset[gid][j]
                else:
                    j = prev_coset[gid][j]
                    vals = periods[gid, j]
                for i, (a, b) in enumerate(pairs):
                    acc[i] += sign * (pref[a] * vals[b] - pref[b] * vals[a])
                for k in range(n_chars):
                    pref[k] += sign * vals[k]
            if j != start or any(pref):
                raise AssertionError("Hecke transport does not close on a relator")
        transformed[r] = acc
    return [
        [sum(coeff * transformed[r][i] for r, coeff in z.items()) for z in cycles]
        for i in range(len(pairs))
    ]


def _certify_hecke_matrix(pi, q, cup_data, pairings, matrices):
    """Check the operator on a Hecke-stable cup span using exact rational matrices."""
    from sympy import Matrix, eye, zeros

    m_pair = cup_data["m_pair"]
    _, x_mat = exact_det_and_solve(m_pair, pairings)
    x = Matrix(x_mat)
    if x * Matrix(m_pair) != Matrix(pairings):
        raise AssertionError("Hecke pairing matrix identity failed")
    boundary = Matrix([cup_data["boundary_rows"][i] for i in cup_data["indep_pair_indices"]])
    eis = q + 1
    if boundary.rank() != cup_data["rk_bdry"] or x * boundary != eis * boundary:
        raise AssertionError("Hecke action on the boundary is not the degree scalar")

    roots, rem = factor_int_roots(charpoly_exact(x_mat), bound=max(50, eis))
    if roots.get(eis, 0) != cup_data["rk_bdry"]:
        raise AssertionError("Unexpected multiplicity of the boundary eigenvalue")
    # A characteristic polynomial with repeated roots alone cannot detect Jordan blocks.
    split = len(rem) == 1
    if split:
        identity = eye(x.rows)
        product = identity
        for root in roots:
            product = product * (x - root * identity)
        if product != zeros(x.rows):
            raise AssertionError("Hecke operator failed the square-free polynomial identity")
    if matrices is not None:
        matrices.append(x_mat)
    return {
        "pi": list(pi),
        "norm": q,
        "eisenstein_eig": eis,
        "eisenstein_mult": roots[eis],
        "cuspidal_eigs": {str(r): m for r, m in sorted(roots.items()) if r != eis},
        "rem_deg": len(rem) - 1,
        "boundary_scalar": True,
        "split_semisimple": split,
    }


def _integral_hecke_eigenspaces(cup, matrices, first, projectors):
    """Measure the simultaneous eigenspace splitting in the saturated cup span.

    Columns of C are periods of the selected cups on a basis of the image
    of all integral cycles. Thus the saturated lattice in their rational
    span is Z^r in period coordinates, also when the span is proper.
    """
    from flint import fmpz_mat
    from sympy import Matrix, eye, zeros

    def integral(matrix):
        if any(not x.is_Integer for x in matrix):
            raise AssertionError("Nonintegral operator or restriction in period coordinates")
        return fmpz_mat([[int(x) for x in row] for row in matrix.tolist()])

    def kernel(matrix):
        # A unimodular Hermite transformation gives a saturated integral kernel.
        h, u = integral(matrix.T).hnf(transform=True)
        rows = [v for r, v in zip(h.tolist(), u.tolist()) if not any(r)]
        return Matrix(rows).T if rows else zeros(matrix.cols, 0)

    def quotient(columns):
        # The torsion in the cokernel is the index in the column saturation.
        if not columns.cols:
            return []
        smith = integral(columns).snf()
        diagonal = [abs(int(smith[i, i])) for i in range(columns.cols)]
        if 0 in diagonal:
            raise AssertionError("Dependent integral eigenvectors")
        return [d for d in diagonal if d != 1]

    selected = cup["indep_pair_indices"]
    c = Matrix(cup["period_basis"])[:, selected]
    c_inv = c.inv()
    restriction = Matrix([cup["boundary_rows"][i] for i in selected]).T * c_inv
    cusp = kernel(restriction)
    operators = [c * Matrix(x).T * c_inv for x in matrices]
    for operator in operators:
        integral(operator)

    identity = eye(c.rows)
    denominators = {}
    lattices = {}
    for key, projector in projectors.items():
        p = c * projector.T * c_inv
        denominators[key] = math.lcm(*(int(x.q) for x in p))
        lattices[key] = kernel(operators[0] - first[key] * identity)
        if lattices[key].cols != p.trace():
            raise AssertionError("Integral eigenlattice has the wrong rank")
    degree = lattices.pop("eisenstein_eig")
    cuspidal = Matrix.hstack(*lattices.values()) if lattices else zeros(c.rows, 0)
    if cuspidal.cols != cusp.cols or not (restriction * cuspidal).is_zero_matrix:
        raise AssertionError("The non-degree eigenvectors do not span the cuspidal kernel")
    joint = quotient(degree.row_join(cuspidal))
    boundary_cusp = quotient(degree.row_join(cusp))
    within_cusp = quotient(cuspidal)
    if math.prod(joint) != math.prod(boundary_cusp) * math.prod(within_cusp):
        raise AssertionError("Integral splitting indices are inconsistent")
    if (joint[-1] if joint else 1) != math.lcm(*denominators.values()):
        raise AssertionError("The quotient exponent disagrees with projector denominators")
    return {
        "projector_denominators": denominators,
        "joint_quotient": joint,
        "boundary_cusp_quotient": boundary_cusp,
        "cuspidal_quotient": within_cusp,
        "integral_operators": len(operators),
    }


def certify_joint_hecke_eigenspaces(
    matrices: list, hecke_out: list[dict], cup: dict | None = None
) -> dict:
    """Certify a common decomposition on one level, including primes with coincident traces.

    The first prime must separate the proposed eigenvalues. All matrices must use
    the same cup basis and appear in the same order as the trace records.
    Pass cup data with a period basis to measure integral splitting indices.
    """
    from sympy import Matrix, eye, zeros

    if not matrices or len(matrices) != len(hecke_out):
        raise ValueError("Supply one matrix for each prime at a nonempty level")
    first = hecke_out[0]
    keys = ["eisenstein_eig"] + sorted(k for k in first if k.startswith("ec_trace_"))
    if len({first[k] for k in keys}) != len(keys):
        raise ValueError("The first prime must separate the trace families")
    x = Matrix(matrices[0])
    identity = eye(x.rows)
    projectors = {}
    dimensions = {}
    for key in keys:
        value = first[key]
        projector = identity
        for other in keys:
            if other != key:
                a = first[other]
                projector = projector * (x - a * identity) / (value - a)
        if projector * projector != projector or projector * x != value * projector:
            raise AssertionError("Invalid rational Hecke eigenprojector")
        if not projector.trace():
            raise AssertionError("Missing simultaneous eigenspace")
        projectors[key] = projector
        dimensions[key] = int(projector.trace())
    if sum(projectors.values(), zeros(x.rows)) != identity:
        raise AssertionError("Hecke eigenprojectors do not resolve the identity")
    for mat, record in zip(matrices, hecke_out):
        expected = sum((record[k] * projectors[k] for k in keys), zeros(x.rows))
        if Matrix(mat) != expected:
            raise AssertionError(f"Joint Hecke decomposition failed at {record['pi']}")
    result = {
        "separating_prime": first["pi"],
        "primes_checked": len(matrices),
        "dimensions": dimensions,
    }
    if cup is not None:
        result["integral"] = _integral_hecke_eigenspaces(cup, matrices, first, projectors)
    return result


def direct_h2_hecke_zi(
    cx: dict,
    pi: GInt,
    eval_12_fast,
    cup_data: dict,
    *,
    matrices: list | None = None,
) -> dict:
    """Evaluate T_pi on a stable Gaussian cup span and optionally collect its matrix."""
    pairings = _hecke_cup_pairings(
        cx, pi, eval_12_fast, cup_data, norm=gauss_norm, mod=gauss_mod_ideal,
        div=gauss_div_exact, inv=gauss_inv_mod, mul=gauss_mul, sub=gauss_sub,
        matmul=gmat_mul, mod2_key=_gauss_mod2_key,
    )
    return _certify_hecke_matrix(pi, gauss_norm(pi), cup_data, pairings, matrices)


def certify_zi_central_involution_parity(cx: dict) -> dict:
    """Compute exact L = diag(i, -i) eigenspace dimensions on H^1(Gamma) and H^1_cusp(Gamma)."""
    idx = cx["index"]
    cosets = cx["cosets"]
    k2i = cx["k2i"]
    kfn = cx["kfn"]
    act = cx["act"]
    tree = cx["tree"]
    e2g = cx["e2g"]
    gen_edges = cx["gen_edges"]
    gens = cx["gens"]
    rels = cx["rels"]

    d2t_rows = []
    for rel in rels:
        d: dict[int, int] = {}
        for g, s in rel:
            nv = d.get(g, 0) + s
            if nv == 0:
                d.pop(g, None)
            else:
                d[g] = nv
        d2t_rows.append(d)
    piv_d2t = sparse_rref_mod(d2t_rows, _P1)
    free_gens = [g for g in range(len(gens)) if g not in piv_d2t]
    b1 = len(free_gens)
    h1_basis = []
    for fg in free_gens:
        v = [0] * len(gens)
        v[fg] = 1
        for pc in sorted(piv_d2t.keys(), reverse=True):
            s = 0
            for c2, v2 in piv_d2t[pc].items():
                if c2 != pc and v[c2] != 0:
                    s = (s + v2 * v[c2]) % _P1
            v[pc] = (-s) % _P1
        h1_basis.append(v)

    pi_l = [k2i[kfn(gmat_mul(G_L, rep))] for rep in cosets]
    h_diff = [[0] * b1 for _ in range(idx)]
    vis = {0}
    qq = deque([0])
    while qq:
        u = qq.popleft()
        for gi in range(4):
            for sgn in (1, -1):
                if (u, gi, sgn) in tree:
                    v = act[(u, gi, sgn)]
                    if v not in vis:
                        vis.add(v)
                        eg = e2g[(pi_l[u], gi, sgn)]
                        row = h_diff[u][:]
                        if eg is not None:
                            gid, es = eg
                            for k in range(b1):
                                row[k] = (row[k] + es * h1_basis[k][gid]) % _P1
                        h_diff[v] = row
                        qq.append(v)

    m_l = [[0] * b1 for _ in range(b1)]
    for j, fg in enumerate(free_gens):
        ci, gi = gen_edges[fg]
        ni = act[(ci, gi, 1)]
        eg = e2g[(pi_l[ci], gi, 1)]
        for k in range(b1):
            val = (h_diff[ci][k] - h_diff[ni][k]) % _P1
            if eg is not None:
                gid, es = eg
                val = (val + es * h1_basis[k][gid]) % _P1
            m_l[k][j] = val

    for i in range(b1):
        for j in range(b1):
            s = sum(m_l[i][t] * m_l[t][j] for t in range(b1)) % _P1
            if s != (1 if i == j else 0):
                raise AssertionError(f"L*^2 != I at {(i, j)}")

    tr_l = sum(m_l[i][i] for i in range(b1)) % _P1
    if tr_l > _P1 // 2:
        tr_l -= _P1
    dim_plus = (b1 + tr_l) // 2
    dim_minus = (b1 - tr_l) // 2
    return {
        "b1": b1,
        "h1_L_plus": dim_plus,
        "h1_L_minus": dim_minus,
        "h1_cusp_L_plus": dim_plus,
        "h1_cusp_L_minus": dim_minus - cx["cusps"],
    }


def certify_g2_character_v6_zi() -> dict:
    """Compute exact character chi_{V_6} of G_2 = SL_2(Z[i]/(2)) (order 48) on H^1(Gamma(2))."""
    cosets = [G_I]
    k2i = {_gauss_mod2_key(G_I): 0}
    q = deque([0])
    act: dict[tuple[int, int, int], int] = {}
    tree: set[tuple[int, int, int]] = set()
    while q:
        ci = q.popleft()
        rep = cosets[ci]
        for gi in range(4):
            for sgn, gm in ((1, _G_GENS[gi]), (-1, _G_INVS[gi])):
                nxt = gmat_mul(rep, gm)
                nk = _gauss_mod2_key(nxt)
                if nk not in k2i:
                    ni = len(cosets)
                    k2i[nk] = ni
                    cosets.append(nxt)
                    q.append(ni)
                    tree.add((ci, gi, sgn))
                    tree.add((ni, gi, -sgn))
                act[(ci, gi, sgn)] = k2i[nk]
    if len(cosets) != 48:
        raise AssertionError(f"Expected |G_2| = 48, got {len(cosets)}")
    gens: list[GMat] = []
    e2g: dict[tuple[int, int, int], tuple[int, int] | None] = {}
    for ci in range(48):
        for gi in range(4):
            if (ci, gi, 1) in tree:
                e2g[(ci, gi, 1)] = None
                e2g[(act[(ci, gi, 1)], gi, -1)] = None
            else:
                ni = act[(ci, gi, 1)]
                gid = len(gens)
                gens.append(gmat_mul(gmat_mul(cosets[ci], _G_GENS[gi]), gmat_inv(cosets[ni])))
                e2g[(ci, gi, 1)] = (gid, 1)
                e2g[(ni, gi, -1)] = (gid, -1)
    rels = []
    for ci in range(48):
        for rel in FINE_ZI_RELATORS:
            cur = ci
            w = []
            for gi, sgn in rel:
                eg = e2g[(cur, gi, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, gi, sgn)]
            red: list[tuple[int, int]] = []
            for gid, sgn in w:
                if red and red[-1][0] == gid and red[-1][1] == -sgn:
                    red.pop()
                else:
                    red.append((gid, sgn))
            if red:
                rels.append(tuple(red))

    g2_gens = (
        (((1, 0), (2, 0)), ((0, 0), (1, 0))),
        (((1, 0), (0, 2)), ((0, 0), (1, 0))),
        (((1, 0), (0, 0)), ((2, 0), (1, 0))),
        (((1, 0), (0, 0)), ((0, 2), (1, 0))),
        (((-1, 0), (0, 0)), ((0, 0), (-1, 0))),
    )
    pts = sorted(
        {
            (gauss_canon8((u, v)), gauss_canon8((u2, v2)))
            for u in range(4) for v in range(2) for u2 in range(4) for v2 in range(2)
        }
    )
    seen = set()
    orbits = []
    for pt in pts:
        if pt in seen:
            continue
        orb = []
        qq = deque([pt])
        seen.add(pt)
        while qq:
            a0, c0 = qq.popleft()
            orb.append((_IDX8[a0], _IDX8[c0]))
            for g in g2_gens:
                na = gauss_canon8(gauss_add(gauss_mul(g[0][0], a0), gauss_mul(g[0][1], c0)))
                nc = gauss_canon8(gauss_add(gauss_mul(g[1][0], a0), gauss_mul(g[1][1], c0)))
                if (na, nc) not in seen:
                    seen.add((na, nc))
                    qq.append((na, nc))
        orbits.append(tuple(orb))

    gfacts = [factor_sl2_zi(m) for m in gens]
    base_specs = []
    base_vecs = []
    for orb in orbits:
        if len(base_specs) == 6:
            break
        raw = []
        for gf in gfacts:
            tr, ti = 0, 0
            for ia, ic in orb:
                vr, vi = _accum_sczech_e4(gf, ia, ic)
                tr += vr
                ti += vi
            raw.append((tr, ti))
        for comp in (0, 1):
            if len(base_specs) == 6:
                break
            v = [z[comp] for z in raw]
            if not any(v) or any(sum(s * v[gid] for gid, s in rel) != 0 for rel in rels):
                continue
            rows = [{c: x % _P1 for c, x in enumerate(r) if x % _P1} for r in base_vecs + [v]]
            if len(sparse_rref_mod(rows, _P1)) > len(base_vecs):
                base_vecs.append(v)
                base_specs.append((orb, comp))

    # Pick 6 invertible columns and invert B
    a_mat = [[Fraction(base_vecs[r][c]) for c in range(len(gens))] for r in range(6)]
    used_cols = []
    for r in range(6):
        pc = next(c for c in range(len(gens)) if a_mat[r][c] != 0)
        used_cols.append(pc)
        pv = a_mat[r][pc]
        a_mat[r] = [x / pv for x in a_mat[r]]
        for r2 in range(6):
            if r2 != r and a_mat[r2][pc] != 0:
                f = a_mat[r2][pc]
                a_mat[r2] = [a_mat[r2][c] - f * a_mat[r][c] for c in range(len(gens))]
    b_mat = [[base_vecs[i][used_cols[j]] for j in range(6)] for i in range(6)]
    _, binv = exact_det_and_solve(b_mat, [[1 if i == j else 0 for j in range(6)] for i in range(6)])
    # Also check the inverse by multiplication on the left.
    for i in range(6):
        for j in range(6):
            s = sum(b_mat[i][k] * binv[k][j] for k in range(6))
            if s != (1 if i == j else 0):
                raise AssertionError("B * Binv != I")

    chi_vals: list[int] = []
    chi_l = None
    l_key = _gauss_mod2_key(G_L)
    for g in cosets:
        gi = gmat_inv(g)
        c_mat = [[Fraction(0)] * 6 for _ in range(6)]
        for j, gc in enumerate(used_cols):
            cg = gmat_mul(gmat_mul(g, gens[gc]), gi)
            gf = factor_sl2_zi(cg)
            for i, (orb, comp) in enumerate(base_specs):
                tr, ti = 0, 0
                for ia, ic in orb:
                    vr, vi = _accum_sczech_e4(gf, ia, ic)
                    tr += vr
                    ti += vi
                c_mat[i][j] = Fraction(tr if comp == 0 else ti)
        mg = [[sum(c_mat[i][k] * binv[k][j] for k in range(6)) for j in range(6)] for i in range(6)]
        tr1 = sum(mg[i][i] for i in range(6))
        if tr1.denominator != 1:
            raise AssertionError(f"Non-integer character trace: {tr1}")
        chi_vals.append(int(tr1.numerator))
        if _gauss_mod2_key(g) == l_key:
            chi_l = int(tr1.numerator)
            # Verify M_L == -I_6 explicitly!
            for i in range(6):
                for j in range(6):
                    if mg[i][j] != (-1 if i == j else 0):
                        raise AssertionError("L does not act as -I_6 on V_6!")

    norm_sq = sum(x * x for x in chi_vals)
    if norm_sq % 48 != 0:
        raise AssertionError("Character inner product not integral")
    return {
        "order_G2": 48,
        "dim_V6": 6,
        "chi_L": chi_l,
        "L_acts_as_minus_identity": (chi_l == -6),
        "inner_product_V6_V6": norm_sq // 48,
        "trivial_multiplicity": sum(chi_vals) // 48,
        "character_value_multiplicities": {str(k): v for k, v in sorted(Counter(chi_vals).items())},
    }


# =============================================================================
# 3. O_{-7} (D = -7): Swan 4-Relator Presentation, Branch-Orbit Sczech & Direct H^2 Hecke
# =============================================================================

_O7_GENS = (O7_T1, O7_TTAU, O7_S)
_O7_INVS = tuple(m7_inv(m) for m in _O7_GENS)
SWAN_O7_RELATORS: tuple[tuple[tuple[int, int], ...], ...] = (
    ((2, 1), (2, 1)),
    ((0, 1), (2, 1), (0, 1), (2, 1), (0, 1), (2, 1)),
    ((0, 1), (1, 1), (0, -1), (1, -1)),
    ((1, 1), (2, 1), (1, -1), (0, 1), (2, 1), (1, 1), (2, 1), (1, -1), (0, 1), (2, 1)),
)


def o7_mod_ideal(z: O7Int, pi: O7Int) -> O7Int:
    n = o7_norm(pi)
    num = o7_mul(z, o7_conj(pi))
    return o7_sub(z, o7_mul((num[0] // n, num[1] // n), pi))


def o7_div_exact(z: O7Int, d: O7Int) -> O7Int:
    num = o7_mul(z, o7_conj(d))
    nd = o7_norm(d)
    if num[0] % nd != 0 or num[1] % nd != 0:
        raise ValueError(f"{z} is not divisible by {d} in O_{{-7}}")
    return (num[0] // nd, num[1] // nd)


def o7_inv_mod(z: O7Int, pi: O7Int) -> O7Int:
    g, x, _ = o7_egcd(z, pi)
    if o7_norm(g) != 1:
        raise ValueError(f"{z} not invertible mod {pi} in O_{{-7}}")
    return o7_mod_ideal(o7_mul(x, o7_conj(g)), pi)


def _o7_p1_row(c: O7Int, d: O7Int, pi: O7Int) -> tuple[O7Int, O7Int]:
    c0, d0 = o7_mod_ideal(c, pi), o7_mod_ideal(d, pi)
    if c0 == (0, 0):
        return ((0, 0), (1, 0))
    if d0 == (0, 0):
        return ((1, 0), (0, 0))
    g, x, _ = o7_egcd(c0, pi)
    if o7_norm(g) == 1:
        return ((1, 0), o7_mod_ideal(o7_mul(d0, o7_mul(x, o7_conj(g))), pi))
    g2, x2, _ = o7_egcd(d0, pi)
    if o7_norm(g2) != 1:
        raise ValueError(f"Non-coprime row ({c}, {d}) mod prime {pi} in O_{{-7}}")
    return (o7_mod_ideal(o7_mul(c0, o7_mul(x2, o7_conj(g2))), pi), (1, 0))


def _o7_mod2_key(m: O7Mat) -> tuple[int, ...]:
    return (
        m[0][0][0] & 1, m[0][0][1] & 1,
        m[0][1][0] & 1, m[0][1][1] & 1,
        m[1][0][0] & 1, m[1][0][1] & 1,
        m[1][1][0] & 1, m[1][1][1] & 1,
    )


def build_o7_bianchi_complex(level_n: O7Int | None) -> dict:
    """Build exact torsion-free Schreier 2-complex and cusp tori for
    Gamma = (Gamma(2) cap Gamma_0(level_n)) / {+/-I} < PSL_2(O_{-7}).
    """
    def kfn(m: O7Mat):
        if level_n is None:
            return _o7_mod2_key(m)
        return (_o7_mod2_key(m), _o7_p1_row(m[1][0], m[1][1], level_n))

    cosets = [O7_I]
    k2i = {kfn(O7_I): 0}
    q = deque([0])
    act: dict[tuple[int, int, int], int] = {}
    tree: set[tuple[int, int, int]] = set()
    while q:
        ci = q.popleft()
        rep = cosets[ci]
        for gi in range(3):
            for sgn, gm in ((1, _O7_GENS[gi]), (-1, _O7_INVS[gi])):
                nxt = m7_mul(rep, gm)
                nk = kfn(nxt)
                if nk not in k2i:
                    ni = len(cosets)
                    k2i[nk] = ni
                    cosets.append(nxt)
                    q.append(ni)
                    tree.add((ci, gi, sgn))
                    tree.add((ni, gi, -sgn))
                act[(ci, gi, sgn)] = k2i[nk]
    idx = len(cosets)

    # Verify torsion-freeness (0 fixed points for S, T1*S, Ttau*S*Ttau^{-1}*T1*S)
    for word in (
        ((2, 1),),
        ((0, 1), (2, 1)),
        ((1, 1), (2, 1), (1, -1), (0, 1), (2, 1)),
    ):
        for ci in range(idx):
            cur = ci
            for gi, sgn in word:
                cur = act[(cur, gi, sgn)]
            if cur == ci:
                raise AssertionError(f"Unexpected torsion fixed point on O_-7 level {level_n}")

    seen_c: set[int] = set()
    orbs: list[list[int]] = []
    for ci in range(idx):
        if ci not in seen_c:
            orb = []
            qq = deque([ci])
            seen_c.add(ci)
            while qq:
                u = qq.popleft()
                orb.append(u)
                for gi in (0, 1):
                    for sgn in (1, -1):
                        v = act[(u, gi, sgn)]
                        if v not in seen_c:
                            seen_c.add(v)
                            qq.append(v)
            orbs.append(orb)

    gens: list[O7Mat] = []
    e2g: dict[tuple[int, int, int], tuple[int, int] | None] = {}
    for ci in range(idx):
        for gi in range(3):
            if (ci, gi, 1) in tree:
                e2g[(ci, gi, 1)] = None
                e2g[(act[(ci, gi, 1)], gi, -1)] = None
            else:
                ni = act[(ci, gi, 1)]
                gid = len(gens)
                gens.append(m7_mul(m7_mul(cosets[ci], _O7_GENS[gi]), m7_inv(cosets[ni])))
                e2g[(ci, gi, 1)] = (gid, 1)
                e2g[(ni, gi, -1)] = (gid, -1)

    rels: list[tuple[tuple[int, int], ...]] = []
    for ci in range(idx):
        for rel in SWAN_O7_RELATORS:
            cur = ci
            w = []
            for gi, sgn in rel:
                eg = e2g[(cur, gi, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, gi, sgn)]
            if cur != ci:
                raise AssertionError("Swan relator failed to close")
            red: list[tuple[int, int]] = []
            for gid, sgn in w:
                if red and red[-1][0] == gid and red[-1][1] == -sgn:
                    red.pop()
                else:
                    red.append((gid, sgn))
            if red:
                rels.append(tuple(red))

    tori = []
    for orb in orbs:
        ci = orb[0]
        pos = {ci: (0, 0)}
        qq = deque([ci])
        bvecs = []
        while qq:
            u = qq.popleft()
            x, y = pos[u]
            for gi, dx, dy in ((0, 1, 0), (1, 0, 1)):
                v = act[(u, gi, 1)]
                if v not in pos:
                    pos[v] = (x + dx, y + dy)
                    qq.append(v)
                else:
                    vx, vy = pos[v]
                    if (x + dx - vx, y + dy - vy) != (0, 0):
                        bvecs.append((x + dx - vx, y + dy - vy))
        v1, v2 = _hnf_2d_lattice(bvecs, len(pos))

        def _trace(dx: int, dy: int, start: int = ci) -> list[tuple[int, int]]:
            cur = start
            w: list[tuple[int, int]] = []
            for _ in range(abs(dx)):
                sgn = 1 if dx > 0 else -1
                eg = e2g[(cur, 0, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 0, sgn)]
            for _ in range(abs(dy)):
                sgn = 1 if dy > 0 else -1
                eg = e2g[(cur, 1, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 1, sgn)]
            if cur != start:
                raise AssertionError("O_-7 cusp torus loop failed to close")
            return w

        tori.append((_trace(*v1), _trace(*v2)))

    return {
        "level_n": level_n,
        "index": idx,
        "cusps": len(orbs),
        "gens": gens,
        "rels": rels,
        "tori": tori,
    }


def _accum_branch_e7(gens, j: int, u: int, v: int) -> O7Int:
    ar, ai = 0, 0
    f2j = F2_TAB_E7[j]
    wpj = WP_TAB_E7[j]
    g2j = G2_TAB_E7[j]
    zzj = ZZ_TAB_E7[j]
    for typ, q in gens:
        if typ == "S":
            zr, zi = zzj[u][v]
            ar += zr
            ai += zi
            u, v = v, _NEG8_E7[u]
        else:
            qc = o7_conj(q)
            if u != 0:
                pr, pi = o7_mul(qc, f2j[u])
                ar -= pr
                ai -= pi
            else:
                if v != 0:
                    pr, pi = o7_mul(q, wpj[v])
                    ar -= pr
                    ai -= pi
                dq = o7_sub(q, qc)
                gr, gi = o7_mul(dq, g2j)
                ar += gr
                ai += gi
            iq = _IDX8_E7[o7_canon8(q)]
            v = _ADD8_E7[_MUL8_E7[iq][u]][v]
    return (ar, ai)


def build_o7_branch_orbit_sczech_basis(cx: dict) -> tuple[list[list[int]], object, list[int]]:
    """Evaluate nine branch-orbit characters and their Atkin-Lehner pullbacks."""
    gens: list[O7Mat] = cx["gens"]
    rels = cx["rels"]
    level_n: O7Int = cx["level_n"]

    # All lifts I + 2A, with A of trace zero over O/(tau) = F_2.
    g2_mod8 = {(((1 + 2*a, 0), (2*b, 0)), ((2*c, 0), (1 + 2*a, 0)))
               for a in range(2) for b in range(2) for c in range(2)}
    pts = sorted(
        {
            (o7_canon8((u, v)), o7_canon8((u2, v2)))
            for u in range(4) for v in range(2) for u2 in range(4) for v2 in range(2)
        }
    )
    seen = set()
    orbits = []
    for pt in pts:
        if pt in seen:
            continue
        orb = []
        q = deque([pt])
        seen.add(pt)
        while q:
            a0, c0 = q.popleft()
            orb.append((_IDX8_E7[a0], _IDX8_E7[c0]))
            for m in g2_mod8:
                na = o7_canon8(o7_add(o7_mul(a0, m[0][0]), o7_mul(c0, m[1][0])))
                nc = o7_canon8(o7_add(o7_mul(a0, m[0][1]), o7_mul(c0, m[1][1])))
                if (na, nc) not in seen:
                    seen.add((na, nc))
                    q.append((na, nc))
        orbits.append(tuple(orb))

    gen_facts = [factor_sl2_o7_with_divisions(m)[0] for m in gens]
    base_specs = []
    base_vecs = []
    for j in (0, 1, 2):
        for orb in orbits:
            if len(base_specs) == 9:
                break
            raw = []
            for gf in gen_facts:
                tr, ti = 0, 0
                for iu, iv in orb:
                    vr, vi = _accum_branch_e7(gf, j, iu, iv)
                    tr += vr
                    ti += vi
                raw.append((tr, ti))
            for comp in (0, 1):
                if len(base_specs) == 9:
                    break
                v = [z[comp] for z in raw]
                g = 0
                for x in v:
                    g = math.gcd(g, abs(x))
                if g == 0:
                    continue
                v = [x // g for x in v]
                if any(sum(sgn * v[gid] for gid, sgn in rel) != 0 for rel in rels):
                    continue
                test_rows = [{c: val % _P1 for c, val in enumerate(row) if val % _P1} for row in base_vecs + [v]]
                if len(sparse_rref_mod(test_rows, _P1)) > len(base_vecs):
                    base_vecs.append(v)
                    base_specs.append((j, orb, comp, g))
    if len(base_specs) != 9:
        raise AssertionError(f"Expected 9 O_-7 branch-orbit homs, found {len(base_specs)}")

    def al_o7(m: O7Mat) -> O7Mat:
        a, b = m[0]
        c, d = m[1]
        return ((d, o7_neg(o7_div_exact(c, level_n))), (o7_neg(o7_mul(level_n, b)), a))

    al_facts = [factor_sl2_o7_with_divisions(al_o7(m))[0] for m in gens]
    all_vecs = list(base_vecs)
    for j, orb, comp, g in base_specs:
        v_al = []
        for gf in al_facts:
            tr, ti = 0, 0
            for iu, iv in orb:
                vr, vi = _accum_branch_e7(gf, j, iu, iv)
                tr += vr
                ti += vi
            val = tr if comp == 0 else ti
            if val % g != 0:
                raise AssertionError(f"O_-7 AL divisibility failed: {val} % {g}")
            v_al.append(val // g)
        if any(sum(sgn * v_al[gid] for gid, sgn in rel) != 0 for rel in rels):
            raise AssertionError("O_-7 AL relator check failed")
        all_vecs.append(v_al)

    unique_keys = []
    key_to_idx = {}
    for j, orb, _, _ in base_specs:
        if (j, orb) not in key_to_idx:
            key_to_idx[(j, orb)] = len(unique_keys)
            unique_keys.append((j, orb))

    def eval_18_fast(m: O7Mat) -> list[int]:
        gf = factor_sl2_o7_with_divisions(m)[0]
        gf_al = factor_sl2_o7_with_divisions(al_o7(m))[0]
        vb, va = [], []
        for j, orb in unique_keys:
            br, bi, ar, ai = 0, 0, 0, 0
            for iu, iv in orb:
                r1, i1 = _accum_branch_e7(gf, j, iu, iv)
                br += r1
                bi += i1
                r2, i2 = _accum_branch_e7(gf_al, j, iu, iv)
                ar += r2
                ai += i2
            vb.append((br, bi))
            va.append((ar, ai))
        out = [_checked_division(vb[key_to_idx[(j, orb)]][comp], g) for j, orb, comp, g in base_specs]
        out.extend(_checked_division(va[key_to_idx[(j, orb)]][comp], g) for j, orb, comp, g in base_specs)
        return out

    return all_vecs, eval_18_fast, [len(o) for _, o in unique_keys]


def direct_h2_hecke_o7(
    cx: dict,
    pi: O7Int,
    eval_18_fast,
    cup_data: dict,
    *,
    matrices: list | None = None,
) -> dict:
    """Evaluate T_pi on a stable O_{-7} cup span and optionally collect its matrix."""
    pairings = _hecke_cup_pairings(
        cx, pi, eval_18_fast, cup_data, norm=o7_norm, mod=o7_mod_ideal,
        div=o7_div_exact, inv=o7_inv_mod, mul=o7_mul, sub=o7_sub,
        matmul=m7_mul, mod2_key=_o7_mod2_key,
    )
    return _certify_hecke_matrix(pi, o7_norm(pi), cup_data, pairings, matrices)


# =============================================================================
# 4. Z[omega] (D = -3): Fine Presentation & J_{-3} Transfer Eisenstein Cup Products
# =============================================================================

E_L: EMat = (((0, 1), (0, 0)), ((0, 0), (-1, -1)))
_E_GENS = (E_T1, E_TW, E_S, E_L)
_E_INVS = tuple(emat_inv(m) for m in _E_GENS)
FINE_ZW_RELATORS: tuple[tuple[tuple[int, int], ...], ...] = (
    ((2, 1), (2, 1)),
    ((3, 1), (3, 1), (3, 1)),
    ((2, 1), (3, 1), (2, 1), (3, 1)),
    ((0, 1), (1, 1), (0, -1), (1, -1)),
    ((3, 1), (0, 1), (3, -1), (0, 1), (1, 1)),
    ((3, 1), (1, 1), (3, -1), (0, -1)),
    ((0, 1), (2, 1), (0, 1), (2, 1), (0, 1), (2, 1)),
    ((1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1)),
)


def _e_sub(a: EInt, b: EInt) -> EInt:
    return (a[0] - b[0], a[1] - b[1])


def _e_neg(a: EInt) -> EInt:
    return (-a[0], -a[1])


def _e_conj(a: EInt) -> EInt:
    return (a[0] - a[1], -a[1])


def _e_divmod(a: EInt, b: EInt) -> tuple[EInt, EInt]:
    nb = eisenstein_norm(b)
    num = eisenstein_mul(a, _e_conj(b))
    q0, q1 = num[0] // nb, num[1] // nb
    best_q = (q0, q1)
    best_r = _e_sub(a, eisenstein_mul(best_q, b))
    best_n = eisenstein_norm(best_r)
    for d0, d1 in ((1, 0), (0, 1), (1, 1)):
        qc = (q0 + d0, q1 + d1)
        rc = _e_sub(a, eisenstein_mul(qc, b))
        nc = eisenstein_norm(rc)
        if nc < best_n:
            best_n, best_q, best_r = nc, qc, rc
    return best_q, best_r


def _e_egcd(a: EInt, b: EInt) -> tuple[EInt, EInt, EInt]:
    x0, x1 = (1, 0), (0, 0)
    y0, y1 = (0, 0), (1, 0)
    while b != (0, 0):
        q, r = _e_divmod(a, b)
        a, b = b, r
        x0, x1 = x1, _e_sub(x0, eisenstein_mul(q, x1))
        y0, y1 = y1, _e_sub(y0, eisenstein_mul(q, y1))
    return a, x0, y0


def _e_mod_ideal(z: EInt, pi: EInt) -> EInt:
    n = eisenstein_norm(pi)
    num = eisenstein_mul(z, _e_conj(pi))
    return _e_sub(z, eisenstein_mul((num[0] // n, num[1] // n), pi))


def _e_div_exact(z: EInt, d: EInt) -> EInt:
    num = eisenstein_mul(z, _e_conj(d))
    nd = eisenstein_norm(d)
    if num[0] % nd != 0 or num[1] % nd != 0:
        raise ValueError(f"{z} not divisible by {d} in Z[omega]")
    return (num[0] // nd, num[1] // nd)


def _e_p1_row(c: EInt, d: EInt, pi: EInt) -> tuple[EInt, EInt]:
    c0, d0 = _e_mod_ideal(c, pi), _e_mod_ideal(d, pi)
    if c0 == (0, 0):
        return ((0, 0), (1, 0))
    if d0 == (0, 0):
        return ((1, 0), (0, 0))
    g, x, _ = _e_egcd(c0, pi)
    if eisenstein_norm(g) == 1:
        return ((1, 0), _e_mod_ideal(eisenstein_mul(d0, eisenstein_mul(x, _e_conj(g))), pi))
    g2, x2, _ = _e_egcd(d0, pi)
    if eisenstein_norm(g2) != 1:
        raise ValueError(f"Non-coprime row ({c}, {d}) mod prime {pi} in Z[omega]")
    return (_e_mod_ideal(eisenstein_mul(c0, eisenstein_mul(x2, _e_conj(g2))), pi), (1, 0))


def _e_mod2_key(m: EMat) -> tuple[int, ...]:
    return (
        m[0][0][0] & 1, m[0][0][1] & 1,
        m[0][1][0] & 1, m[0][1][1] & 1,
        m[1][0][0] & 1, m[1][0][1] & 1,
        m[1][1][0] & 1, m[1][1][1] & 1,
    )


def build_zw_bianchi_complex(level_n: EInt | None) -> dict:
    """Build exact torsion-free Schreier 2-complex for Gamma(2) (level_n=None) or
    (Gamma(2) cap Gamma_0(level_n)) / {+/-I} < PSL_2(Z[omega]).
    """
    def kfn(m: EMat):
        if level_n is None:
            return _e_mod2_key(m)
        return (_e_mod2_key(m), _e_p1_row(m[1][0], m[1][1], level_n))

    cosets = [E_I]
    k2i = {kfn(E_I): 0}
    q = deque([0])
    act: dict[tuple[int, int, int], int] = {}
    tree: set[tuple[int, int, int]] = set()
    while q:
        ci = q.popleft()
        rep = cosets[ci]
        for gi in range(4):
            for sgn, gm in ((1, _E_GENS[gi]), (-1, _E_INVS[gi])):
                nxt = emat_mul(rep, gm)
                nk = kfn(nxt)
                if nk not in k2i:
                    ni = len(cosets)
                    k2i[nk] = ni
                    cosets.append(nxt)
                    q.append(ni)
                    tree.add((ci, gi, sgn))
                    tree.add((ni, gi, -sgn))
                act[(ci, gi, sgn)] = k2i[nk]
    idx = len(cosets)

    # Cusp orbits under <T1, Tw, L>
    seen_c: set[int] = set()
    orbs: list[list[int]] = []
    for ci in range(idx):
        if ci not in seen_c:
            orb = []
            qq = deque([ci])
            seen_c.add(ci)
            while qq:
                u = qq.popleft()
                orb.append(u)
                for gi in (0, 1, 3):
                    for sgn in (1, -1):
                        v = act[(u, gi, sgn)]
                        if v not in seen_c:
                            seen_c.add(v)
                            qq.append(v)
            orbs.append(orb)

    gens: list[EMat] = []
    e2g: dict[tuple[int, int, int], tuple[int, int] | None] = {}
    for ci in range(idx):
        for gi in range(4):
            if (ci, gi, 1) in tree:
                e2g[(ci, gi, 1)] = None
                e2g[(act[(ci, gi, 1)], gi, -1)] = None
            else:
                ni = act[(ci, gi, 1)]
                gid = len(gens)
                gens.append(emat_mul(emat_mul(cosets[ci], _E_GENS[gi]), emat_inv(cosets[ni])))
                e2g[(ci, gi, 1)] = (gid, 1)
                e2g[(ni, gi, -1)] = (gid, -1)

    rels = []
    for ci in range(idx):
        for rel in FINE_ZW_RELATORS:
            cur = ci
            w = []
            for gi, sgn in rel:
                eg = e2g[(cur, gi, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, gi, sgn)]
            if cur != ci:
                raise AssertionError("Z[omega] relator failed to close")
            red: list[tuple[int, int]] = []
            for gid, sgn in w:
                if red and red[-1][0] == gid and red[-1][1] == -sgn:
                    red.pop()
                else:
                    red.append((gid, sgn))
            if red:
                rels.append(tuple(red))

    tori = []
    for orb in orbs:
        ci = orb[0]
        pos = {ci: (0, 0)}
        qq = deque([ci])
        bvecs = []
        while qq:
            u = qq.popleft()
            x, y = pos[u]
            for gi, dx, dy in ((0, 1, 0), (1, 0, 1)):
                v = act[(u, gi, 1)]
                if v not in pos:
                    pos[v] = (x + dx, y + dy)
                    qq.append(v)
                else:
                    vx, vy = pos[v]
                    if (x + dx - vx, y + dy - vy) != (0, 0):
                        bvecs.append((x + dx - vx, y + dy - vy))
        v1, v2 = _hnf_2d_lattice(bvecs, len(pos))

        def _trace(dx: int, dy: int, start: int = ci) -> list[tuple[int, int]]:
            cur = start
            w: list[tuple[int, int]] = []
            for _ in range(abs(dx)):
                sgn = 1 if dx > 0 else -1
                eg = e2g[(cur, 0, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 0, sgn)]
            for _ in range(abs(dy)):
                sgn = 1 if dy > 0 else -1
                eg = e2g[(cur, 1, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 1, sgn)]
            if cur != start:
                raise AssertionError("Z[omega] cusp torus loop failed to close")
            return w

        tori.append((_trace(*v1), _trace(*v2)))

    return {
        "level_n": level_n,
        "index": idx,
        "cusps": len(orbs),
        "gens": gens,
        "rels": rels,
        "tori": tori,
    }


def _build_zw_gamma2_over_2theta_cosets() -> tuple[list[EMat], dict]:
    gens = (
        (((1, 0), (2, 0)), ((0, 0), (1, 0))),
        (((1, 0), (0, 2)), ((0, 0), (1, 0))),
        (((1, 0), (0, 0)), ((2, 0), (1, 0))),
        (((1, 0), (0, 0)), ((0, 2), (1, 0))),
        (((-1, 0), (0, 0)), ((0, 0), (-1, 0))),
    )
    reps = [E_I]
    seen = {emat_key12(E_I): 0}
    q = deque([0])
    while q:
        ci = q.popleft()
        for g in gens:
            nxt = emat_mul(reps[ci], g)
            nk = emat_key12(nxt)
            if nk not in seen:
                seen[nk] = len(reps)
                reps.append(nxt)
                q.append(seen[nk])
    if len(reps) != 24:
        raise AssertionError(f"Expected 24 cosets of Gamma(2)/Gamma(2*theta), got {len(reps)}")
    return reps, seen


def build_zw_j3_transfer_basis(cx: dict) -> list[list[int]]:
    """Evaluate five transferred characters and their Atkin-Lehner pullbacks."""
    reps_e, seen_e = _build_zw_gamma2_over_2theta_cosets()
    reps_e_inv = [emat_inv(r) for r in reps_e]

    @cache
    def transfer_j3(m: EMat, cg: EMat, cg_inv: EMat) -> tuple[int, int]:
        tr, ti = 0, 0
        for r in reps_e:
            rm = emat_mul(r, m)
            h = emat_mul(rm, reps_e_inv[seen_e[emat_key12(rm)]])
            ch = emat_mul(emat_mul(cg, h), cg_inv)
            a, c = emat_vec(ch, ((2, 0), (1, 0)))
            jv = eval_j_neg3_euclidean(a, c)[0]
            tr += jv[0]
            ti += jv[1]
        return (tr, ti)

    # First select the 5 base specs on Gamma(2) (tiny: idx=60!)
    cx2 = build_zw_bianchi_complex(None)
    conj_cands = [E_I, E_S, E_T1, E_TW, E_L, emat_mul(E_T1, E_S), emat_mul(E_TW, E_S)]
    base_specs: list[tuple[EMat, int, int]] = []
    base_vecs_g2: list[list[int]] = []
    for cg in conj_cands:
        if len(base_specs) == 5:
            break
        cgi = emat_inv(cg)
        raw = [transfer_j3(m, cg, cgi) for m in cx2["gens"]]
        for comp in (0, 1):
            if len(base_specs) == 5:
                break
            v = [z[comp] for z in raw]
            g = 0
            for x in v:
                g = math.gcd(g, abs(x))
            if g == 0:
                continue
            v = [x // g for x in v]
            if any(sum(s * v[gid] for gid, s in rel) != 0 for rel in cx2["rels"]):
                continue
            rows = [{c: x % _P1 for c, x in enumerate(r) if x % _P1} for r in base_vecs_g2 + [v]]
            if len(sparse_rref_mod(rows, _P1)) > len(base_vecs_g2):
                base_vecs_g2.append(v)
                base_specs.append((cg, comp, g))
    if len(base_specs) != 5:
        raise AssertionError(f"Expected 5 Z[omega] J_-3 transfer homs, found {len(base_specs)}")

    level_n: EInt = cx["level_n"]
    gens: list[EMat] = cx["gens"]
    rels = cx["rels"]

    def al_e(m: EMat) -> EMat:
        a, b = m[0]
        c, d = m[1]
        return ((d, _e_neg(_e_div_exact(c, level_n))), (_e_neg(eisenstein_mul(level_n, b)), a))

    # Share a transfer across the two components of a conjugate.
    unique_cgs: list[EMat] = []
    for cg, _, _ in base_specs:
        if cg not in unique_cgs:
            unique_cgs.append(cg)

    cache_base: dict[EMat, list[tuple[int, int]]] = {}
    cache_al: dict[EMat, list[tuple[int, int]]] = {}
    al_gens = [al_e(m) for m in gens]
    for cg in unique_cgs:
        cgi = emat_inv(cg)
        cache_base[cg] = [transfer_j3(m, cg, cgi) for m in gens]
        cache_al[cg] = [transfer_j3(m, cg, cgi) for m in al_gens]

    all_vecs: list[list[int]] = []
    for cg, comp, g in base_specs:
        v = [_checked_division(z[comp], g) for z in cache_base[cg]]
        if any(sum(s * v[gid] for gid, s in rel) != 0 for rel in rels):
            raise AssertionError("Z[omega] base transfer relator check failed")
        all_vecs.append(v)
    for cg, comp, g in base_specs:
        v = [_checked_division(z[comp], g) for z in cache_al[cg]]
        if any(sum(s * v[gid] for gid, s in rel) != 0 for rel in rels):
            raise AssertionError("Z[omega] AL transfer relator check failed")
        all_vecs.append(v)
    return all_vecs


# =============================================================================
# 5. Explicit Non-Base-Change Elliptic-Curve Frobenius Trace Matchers
# =============================================================================

def count_ec_trace_zi(a2: GInt, a4: GInt, pi: GInt) -> int:
    """Exact Frobenius trace a_pi for y^2 = x^3 + a2*x^2 + a4*x over Z[i]/(pi) (odd prime pi)."""
    npi = gauss_norm(pi)
    if pi[1] == 0:
        p = abs(pi[0])
        # F_{p^2} = F_p[i]/(i^2 + 1)
        sq: dict[tuple[int, int], int] = {}
        for y0 in range(p):
            for y1 in range(p):
                s = ((y0 * y0 - y1 * y1) % p, (2 * y0 * y1) % p)
                sq[s] = sq.get(s, 0) + 1
        pts = 1
        c2 = (a2[0] % p, a2[1] % p)
        c4 = (a4[0] % p, a4[1] % p)
        for x0 in range(p):
            for x1 in range(p):
                x2 = ((x0 * x0 - x1 * x1) % p, (2 * x0 * x1) % p)
                x3 = ((x2[0] * x0 - x2[1] * x1) % p, (x2[0] * x1 + x2[1] * x0) % p)
                t2 = ((c2[0] * x2[0] - c2[1] * x2[1]) % p, (c2[0] * x2[1] + c2[1] * x2[0]) % p)
                t4 = ((c4[0] * x0 - c4[1] * x1) % p, (c4[0] * x1 + c4[1] * x0) % p)
                rhs = ((x3[0] + t2[0] + t4[0]) % p, (x3[1] + t2[1] + t4[1]) % p)
                pts += sq.get(rhs, 0)
        return npi + 1 - pts
    p = npi
    im = (-pi[0] * pow(pi[1], -1, p)) % p
    a2p = (a2[0] + a2[1] * im) % p
    a4p = (a4[0] + a4[1] * im) % p
    pts = 1
    for x in range(p):
        rhs = (x * x * x + a2p * x * x + a4p * x) % p
        if rhs == 0:
            pts += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            pts += 2
    return p + 1 - pts


def count_ec_trace_o7_general(
    a1: O7Int, a2: O7Int, a3: O7Int, a4: O7Int, a6: O7Int, pi: O7Int
) -> int:
    """Exact Frobenius trace a_pi for y^2 + a1*xy + a3*y = x^3 + a2*x^2 + a4*x + a6 over O_{-7}/(pi)."""
    npi = o7_norm(pi)
    if pi[1] == 0:
        p = abs(pi[0])

        def mul_p(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
            return ((u[0] * v[0] - 2 * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0] + u[1] * v[1]) % p)

        def add_p(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
            return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)

        c1 = (a1[0] % p, a1[1] % p)
        c2 = (a2[0] % p, a2[1] % p)
        c3 = (a3[0] % p, a3[1] % p)
        c4 = (a4[0] % p, a4[1] % p)
        c6 = (a6[0] % p, a6[1] % p)
        sq: dict[tuple[int, int], int] = {}
        for y0 in range(p):
            for y1 in range(p):
                s = mul_p((y0, y1), (y0, y1))
                sq[s] = sq.get(s, 0) + 1
        pts = 1
        for x0 in range(p):
            for x1 in range(p):
                x = (x0, x1)
                x2 = mul_p(x, x)
                x3 = mul_p(x2, x)
                rhs = add_p(add_p(x3, mul_p(c2, x2)), add_p(mul_p(c4, x), c6))
                lin = add_p(mul_p(c1, x), c3)
                disc = add_p(((4 * rhs[0]) % p, (4 * rhs[1]) % p), mul_p(lin, lin))
                pts += sq.get(disc, 0)
        return npi + 1 - pts
    p = npi
    t = (-pi[0] * pow(pi[1], -1, p)) % p
    c1 = (a1[0] + a1[1] * t) % p
    c2 = (a2[0] + a2[1] * t) % p
    c3 = (a3[0] + a3[1] * t) % p
    c4 = (a4[0] + a4[1] * t) % p
    c6 = (a6[0] + a6[1] * t) % p
    pts = 1
    for x in range(p):
        rhs = (x * x * x + c2 * x * x + c4 * x + c6) % p
        lin = (c1 * x + c3) % p
        disc = (4 * rhs + lin * lin) % p
        if disc == 0:
            pts += 1
        elif pow(disc, (p - 1) // 2, p) == 1:
            pts += 2
    return p + 1 - pts


# =============================================================================
# 6. Borromean Rings (6_2^3) Zero-Indeterminacy Exact Q Dwyer UT_4 Triple Massey
# =============================================================================

def _ut4_mul_q(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a01, a02, a03, a12, a13, a23 = a
    b01, b02, b03, b12, b13, b23 = b
    return (
        a01 + b01,
        a02 + a01 * b12 + b02,
        a03 + a01 * b13 + a02 * b23 + b03,
        a12 + b12,
        a13 + a12 * b23 + b13,
        a23 + b23,
    )


def _ut4_inv_q(a: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    a01, a02, a03, a12, a13, a23 = a
    return (
        -a01,
        -a02 + a01 * a12,
        -a03 + a01 * a13 + a02 * a23 - a01 * a12 * a23,
        -a12,
        -a13 + a12 * a23,
        -a23,
    )


def _solve_linear_q(rows: list[dict[int, int]], rhs: list[int], n_vars: int) -> list[Fraction] | None:
    """Exact Q linear solver for small sparse systems (e.g. Gamma_BR: 192 x 73)."""
    pivots: dict[int, tuple[dict[int, Fraction], Fraction]] = {}
    for row, b_val in zip(rows, rhs):
        cur = {c: Fraction(v) for c, v in row.items() if v != 0}
        cb = Fraction(b_val)
        while cur:
            col = min(cur.keys())
            if col in pivots:
                f = cur[col]
                prow, pb = pivots[col]
                for c2, v2 in prow.items():
                    nv = cur.get(c2, Fraction(0)) - f * v2
                    if nv == 0:
                        cur.pop(c2, None)
                    else:
                        cur[c2] = nv
                cb -= f * pb
            else:
                pv = cur[col]
                pivots[col] = ({c2: v2 / pv for c2, v2 in cur.items()}, cb / pv)
                break
        else:
            if cb != 0:
                return None
    x = [Fraction(0)] * n_vars
    for col in sorted(pivots.keys(), reverse=True):
        prow, pb = pivots[col]
        s = pb
        for c2, v2 in prow.items():
            if c2 != col:
                s -= v2 * x[c2]
        x[col] = s
    return x


def certify_borromean_triple_massey_exact_q() -> dict:
    """Compute two UT₄ obstructions and their periods on the Borromean tori."""
    def psl_mod8(m: GMat):
        k1 = gmat_mod8(m)
        neg_m = ((gauss_neg(m[0][0]), gauss_neg(m[0][1])), (gauss_neg(m[1][0]), gauss_neg(m[1][1])))
        return min(k1, gmat_mod8(neg_m))

    br_reps = [G_I]
    seen_br = {psl_mod8(G_I)}
    q = deque([G_I])
    br_gens = (BR_A, BR_B, BR_C, gmat_inv(BR_A), gmat_inv(BR_B), gmat_inv(BR_C))
    while q:
        cur = q.popleft()
        for g in br_gens:
            nxt = gmat_mul(cur, g)
            nk = psl_mod8(nxt)
            if nk not in seen_br:
                seen_br.add(nk)
                br_reps.append(nxt)
                q.append(nxt)

    def br_coset_key(m: GMat):
        return min(psl_mod8(gmat_mul(h, m)) for h in br_reps)

    cosets = [G_I]
    k2i = {br_coset_key(G_I): 0}
    q = deque([0])
    act: dict[tuple[int, int, int], int] = {}
    tree: set[tuple[int, int, int]] = set()
    while q:
        ci = q.popleft()
        rep = cosets[ci]
        for gi in range(4):
            for sgn, gm in ((1, _G_GENS[gi]), (-1, _G_INVS[gi])):
                nxt = gmat_mul(rep, gm)
                nk = br_coset_key(nxt)
                if nk not in k2i:
                    ni = len(cosets)
                    k2i[nk] = ni
                    cosets.append(nxt)
                    q.append(ni)
                    tree.add((ci, gi, sgn))
                    tree.add((ni, gi, -sgn))
                act[(ci, gi, sgn)] = k2i[nk]
    idx = len(cosets)
    if idx != 24:
        raise AssertionError(f"Expected index 24 for Gamma_BR in PSL_2(Z[i]), got {idx}")

    gens: list[GMat] = []
    e2g: dict[tuple[int, int, int], tuple[int, int] | None] = {}
    for ci in range(idx):
        for gi in range(4):
            if (ci, gi, 1) in tree:
                e2g[(ci, gi, 1)] = None
                e2g[(act[(ci, gi, 1)], gi, -1)] = None
            else:
                ni = act[(ci, gi, 1)]
                gid = len(gens)
                gens.append(gmat_mul(gmat_mul(cosets[ci], _G_GENS[gi]), gmat_inv(cosets[ni])))
                e2g[(ci, gi, 1)] = (gid, 1)
                e2g[(ni, gi, -1)] = (gid, -1)

    rels: list[tuple[tuple[int, int], ...]] = []
    for ci in range(idx):
        for rel in FINE_ZI_RELATORS:
            cur = ci
            w = []
            for gi, sgn in rel:
                eg = e2g[(cur, gi, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, gi, sgn)]
            red: list[tuple[int, int]] = []
            for gid, sgn in w:
                if red and red[-1][0] == gid and red[-1][1] == -sgn:
                    red.pop()
                else:
                    red.append((gid, sgn))
            if red:
                rels.append(tuple(red))

    phi_a, phi_b, phi_c = [], [], []
    for m in gens:
        try:
            (la, lb, lc), _, _ = borromean_rings_linking_numbers(m)
        except ValueError:
            neg_m = ((gauss_neg(m[0][0]), gauss_neg(m[0][1])), (gauss_neg(m[1][0]), gauss_neg(m[1][1])))
            (la, lb, lc), _, _ = borromean_rings_linking_numbers(neg_m)
        phi_a.append(la)
        phi_b.append(lb)
        phi_c.append(lc)

    d2t_rows: list[dict[int, int]] = []
    for rel in rels:
        if (
            sum(s * phi_a[g] for g, s in rel) != 0
            or sum(s * phi_b[g] for g, s in rel) != 0
            or sum(s * phi_c[g] for g, s in rel) != 0
        ):
            raise AssertionError("Borromean 2-term linking homomorphism failed relator check")
        d: dict[int, int] = {}
        for g, s in rel:
            nv = d.get(g, 0) + s
            if nv == 0:
                d.pop(g, None)
            else:
                d[g] = nv
        d2t_rows.append(d)

    def aw_rhs(pa: list[int], pb: list[int]) -> list[int]:
        out = []
        for rel in rels:
            pref = 0
            s = 0
            for gid, sgn in rel:
                if sgn == -1:
                    s += pa[gid] * pb[gid]
                s += pref * (sgn * pb[gid])
                pref += sgn * pa[gid]
            out.append(-s)
        return out

    alpha_ab = _solve_linear_q(d2t_rows, aw_rhs(phi_a, phi_b), len(gens))
    alpha_bc = _solve_linear_q(d2t_rows, aw_rhs(phi_b, phi_c), len(gens))
    alpha_ca = _solve_linear_q(d2t_rows, aw_rhs(phi_c, phi_a), len(gens))
    if alpha_ab is None or alpha_bc is None or alpha_ca is None:
        raise AssertionError("Pairwise cup product did not vanish over Q on Gamma_BR!")

    def eval_massey_q(pa, pb, pc, a_ab, a_bc) -> list[Fraction]:
        m_pos = [
            (Fraction(pa[g]), a_ab[g], Fraction(0), Fraction(pb[g]), a_bc[g], Fraction(pc[g]))
            for g in range(len(gens))
        ]
        m_neg = [_ut4_inv_q(m) for m in m_pos]
        out = []
        for rel in rels:
            prod = (Fraction(0),) * 6
            for gid, sgn in rel:
                prod = _ut4_mul_q(prod, m_pos[gid] if sgn == 1 else m_neg[gid])
            if any(prod[k] != 0 for k in (0, 1, 3, 4, 5)):
                raise AssertionError(f"Exact Q UT_4 relator verification failed: {prod}")
            out.append(prod[2])
        return out

    m_abc = eval_massey_q(phi_a, phi_b, phi_c, alpha_ab, alpha_bc)
    m_bca = eval_massey_q(phi_b, phi_c, phi_a, alpha_bc, alpha_ca)

    # Evaluate the central commutators of oriented peripheral generators.
    seen_c: set[int] = set()
    cusp_orbs = []
    for ci in range(idx):
        if ci not in seen_c:
            orb = []
            qq = deque([ci])
            seen_c.add(ci)
            while qq:
                u = qq.popleft()
                orb.append(u)
                for gi in (0, 1, 3):
                    for sgn in (1, -1):
                        v = act[(u, gi, sgn)]
                        if v not in seen_c:
                            seen_c.add(v)
                            qq.append(v)
            cusp_orbs.append(orb)

    def eval_massey_on_torus_commutator(pa, pb, pc, a_ab, a_bc, w1, w2) -> Fraction:
        m_pos = [
            (Fraction(pa[g]), a_ab[g], Fraction(0), Fraction(pb[g]), a_bc[g], Fraction(pc[g]))
            for g in range(len(gens))
        ]
        m_neg = [_ut4_inv_q(m) for m in m_pos]

        def eval_word(w):
            p = (Fraction(0),) * 6
            for gid, sgn in w:
                p = _ut4_mul_q(p, m_pos[gid] if sgn == 1 else m_neg[gid])
            return p

        u1 = eval_word(w1)
        u2 = eval_word(w2)
        comm = _ut4_mul_q(_ut4_mul_q(u1, u2), _ut4_mul_q(_ut4_inv_q(u1), _ut4_inv_q(u2)))
        if any(comm[k] != 0 for k in (0, 1, 3, 4, 5)):
            raise AssertionError(f"Torus commutator not central in UT_4: {comm}")
        return comm[2]

    torus_pairings_abc: list[int] = []
    torus_pairings_bca: list[int] = []
    for orb in cusp_orbs:
        ci = orb[0]
        pos = {ci: (0, 0)}
        qq = deque([ci])
        bvecs = []
        while qq:
            u = qq.popleft()
            x, y = pos[u]
            for gi, dx, dy in ((0, 1, 0), (1, 0, 1)):
                v = act[(u, gi, 1)]
                if v not in pos:
                    pos[v] = (x + dx, y + dy)
                    qq.append(v)
                else:
                    vx, vy = pos[v]
                    if (x + dx - vx, y + dy - vy) != (0, 0):
                        bvecs.append((x + dx - vx, y + dy - vy))
        v1, v2 = _hnf_2d_lattice(bvecs, len(pos))

        def _tr(dx, dy, start=ci):
            cur = start
            w = []
            for _ in range(abs(dx)):
                sgn = 1 if dx > 0 else -1
                eg = e2g[(cur, 0, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 0, sgn)]
            for _ in range(abs(dy)):
                sgn = 1 if dy > 0 else -1
                eg = e2g[(cur, 1, sgn)]
                if eg is not None:
                    w.append(eg)
                cur = act[(cur, 1, sgn)]
            return w

        w1, w2 = _tr(*v1), _tr(*v2)
        v_abc = eval_massey_on_torus_commutator(phi_a, phi_b, phi_c, alpha_ab, alpha_bc, w1, w2)
        v_bca = eval_massey_on_torus_commutator(phi_b, phi_c, phi_a, alpha_bc, alpha_ca, w1, w2)
        if v_abc.denominator != 1 or v_bca.denominator != 1:
            raise AssertionError(f"Non-integer Milnor triple pairing: {v_abc}, {v_bca}")
        torus_pairings_abc.append(int(v_abc.numerator))
        torus_pairings_bca.append(int(v_bca.numerator))

    # Verify exact 2x2 non-singular rank over Q on cusp tori (and sum = 0)!
    if sum(torus_pairings_abc) != 0 or sum(torus_pairings_bca) != 0:
        raise AssertionError("Borromean cusp torus pairings do not sum to 0")
    det2 = torus_pairings_abc[0] * torus_pairings_bca[1] - torus_pairings_abc[1] * torus_pairings_bca[0]
    if det2 == 0:
        raise AssertionError("Borromean triple Massey products linearly dependent!")

    # Three tori give b1 >= 3 by duality. Reduction gives the opposite bound.
    b1 = len(gens) - len(sparse_rref_mod(d2t_rows, _P1))
    if b1 != len(cusp_orbs) or b1 != 3 or abs(det2) != 1:
        raise AssertionError("Incomplete Borromean lattice certificate")
    return {
        "index_in_psl2_zi": idx,
        "schreier_gens": len(gens),
        "lifted_relators": len(rels),
        "cusps": len(cusp_orbs),
        "b1": b1,
        "b2": b1 - 1,
        "pairwise_cup_rank_exact_Q": 0,
        "triple_massey_rank_exact_Q": 2,
        "torus_pairings_ABC": torus_pairings_abc,
        "torus_pairings_BCA": torus_pairings_bca,
        "exact_2x2_minor_det": det2,
    }


def _checked_division(value: int, divisor: int) -> int:
    q, remainder = divmod(value, divisor)
    if remainder:
        raise AssertionError("Inexact division in character coordinates")
    return q


def _zi_weighted_base_values(m: GMat) -> list[int]:
    """Six unscaled coordinates used by the Gaussian basis builder."""
    facts = factor_sl2_zi(m)
    # Each parameter orbit consists of independent shifts by 2 modulo 2+2i.
    # Indices for 1, i, 1+i are 1, 4, 5 in _ELEMS8.
    values = []
    for a, c, components in ((4, 5, (0, 1)), (1, 5, (0, 1)), (5, 4, (0,)), (5, 1, (1,))):
        summands = [_accum_sczech_e4(facts, u, v) for u in (a, a+2) for v in (c, c+2)]
        values.extend(sum(x[k] for x in summands) for k in components)
    return values


def _certify_zi_weighted_characters(cx: dict, vectors: list[list[int]]) -> int:
    """For each generator h the weighted defect F(gh)−F(g)−F(h)
    depends on g only through its action on rows modulo 2+2i.
    """
    reps = {gmat_mod8(g): g for g in cx["gens"]}
    if len(reps) != 8:
        raise AssertionError("Missing classes modulo 2+2i")
    for h, row in zip(cx["gens"], zip(*vectors)):
        if _zi_weighted_base_values(h) != [256*x for x in row]:
            raise AssertionError("Gaussian weighted coordinates or divisors changed")
    for g in reps.values():
        left = _zi_weighted_base_values(g)
        for h, row in zip(cx["gens"], zip(*vectors)):
            if _zi_weighted_base_values(gmat_mul(g, h)) != [x + 256*y for x, y in zip(left, row)]:
                raise AssertionError("Nonzero weighted Gaussian defect")
    return len(reps) * len(cx["gens"])


def _integral_base_characters(cx: dict, vectors: list[list[int]], bits: str, tree: tuple):
    """Give the integral H¹ basis dual to chosen first slopes and a cup minor."""
    n = len(bits)
    if len(cx["tori"]) != n or len(vectors) != n:
        raise AssertionError("Wrong number of cusps or base characters")

    def evaluate(v, word):
        return sum(sign*v[j] for j, sign in word)

    relations = []
    for word in cx["rels"]:
        row = Counter()
        for j, sign in word:
            row[j] += sign
        relations.append(row)
    # The modular rank is a lower bound for rational relation rank.
    if len(cx["gens"]) - len(sparse_rref_mod(relations, _P1)) != n:
        raise AssertionError("Unproved upper bound on the first Betti number")
    first = [pair[int(b)] for pair, b in zip(cx["tori"], bits)]
    second = [pair[1-int(b)] for pair, b in zip(cx["tori"], bits)]
    periods = [[evaluate(v, w) for w in first] for v in vectors]
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    det, inv = exact_det_and_solve(periods, identity)
    basis = []
    for i, row in enumerate(inv):
        vals = [sum(x*y for x, y in zip(row, col)) for col in zip(*vectors)]
        if any(x.denominator != 1 for x in vals):
            raise AssertionError("Nonintegral normalized character")
        v = list(map(int, vals))
        if any(evaluate(v, w) for w in cx["rels"]) or [evaluate(v, w) for w in first] != identity[i]:
            raise AssertionError("Invalid integral character or first slopes")
        basis.append(v)

    # At switched cusps use (v,−u) to preserve orientation.
    C = [[(-1)**int(b)*evaluate(v, w) for v in basis] for b, w in zip(bits, second)]
    if C != list(map(list, zip(*C))):
        raise AssertionError("Non-symmetric second-slope matrix")
    # Each edge (i,j) gives C[i,j]*(e_i−e_j). Delete the last cusp.
    minor = [[C[i][j]*(int(k == i) - int(k == j)) for k in range(n-1)] for i, j in tree]
    tree_det, _ = exact_det_and_solve(minor, [r[:-1] for r in identity[:-1]])
    if abs(tree_det) != 1:
        raise AssertionError("Expected a unimodular boundary minor")
    return basis, {
        "index": cx["index"], "b1": n, "generators": len(cx["gens"]), "relations": len(cx["rels"]),
        "first_slope_switches": bits, "sczech_index": abs(int(det)), "second_slope_matrix": C,
        "cup_tree": list(map(list, tree)), "cup_minor_det": int(tree_det), "boundary_rank": n-1,
    }


def certify_base_cup_tables() -> dict:
    """Prove the level-two slope tables and full base boundary cup ranks."""
    result = {}
    for name, builder, chars, bits, tree in (
        ("zi", build_zi_bianchi_complex, build_zi_orbit_averaged_sczech_basis,
         "001011", ((4, 0), (0, 2), (2, 1), (1, 5), (5, 3))),
        ("zw", build_zw_bianchi_complex, build_zw_j3_transfer_basis,
         "00110", ((3, 0), (0, 2), (2, 1), (1, 4))),
        ("o7", build_o7_bianchi_complex, build_o7_branch_orbit_sczech_basis,
         "001010111", ((0, 1), (0, 2), (0, 3), (0, 4), (0, 8), (1, 5), (1, 6), (1, 7))),
    ):
        cx = builder(None)
        # A unit level makes the second degeneracy map a base automorphism.
        # Keep only the first block of the existing two-block evaluators.
        raw = chars(dict(cx, level_n=(1, 0)))
        vectors = (raw if name == "zw" else raw[0])[:len(bits)]
        _, stats = _integral_base_characters(cx, vectors, bits, tree)
        if name == "zi":
            stats["weighted_defect_pairs"] = _certify_zi_weighted_characters(cx, vectors)
        result[name] = stats
    return result
