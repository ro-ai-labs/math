#!/usr/bin/env python3
"""
Paper 19 — Exact Certificate Builder for Primitive Eisenstein Periods and a Gaussian Denominator on SL_3(Z).

Zero floating-point arithmetic and zero assert statements in this module (uses require() raising RuntimeError).
Note: Imported Paper 13 module sl3_ultrafast_up.py performs a one-time floating-point 6x6 matrix inversion
with rounding during universal Voronoi cone setup (lines 121-124), while all congruence differentials,
FLINT HNF/SNF decompositions, and period evaluations here are strictly exact integer/Q(i) arithmetic.
Sign/unit normalization fixes the orientation of Phi_11^prim and Phi_13^prim so that the Z_cusp periods
equal (-24, 0) and (-144, -24), respectively. Authenticates Paper 13's universal Gamma_0''(3) transfer
cache (tau2_G0dbl_p3.pkl) by SHA-256 and exports complete certificates to results/paper19_certificates.json.
"""
import argparse
import hashlib
import json
import math
import os
import pickle
import sys
from collections import Counter, defaultdict
from fractions import Fraction

import flint
import numpy as np
from sympy import QQ_I as K

EXPECTED_TAU2_P3_SHA256 = "e506a9a5c04c9a50e8b04e5eb0a814e6878ad116eeef0e487199445f1abe81b3"
CHI_TAB_13 = [
    (0, 0), (1, 0), (0, 1), (1, 0), (-1, 0), (0, 1), (0, 1),
    (0, -1), (0, -1), (1, 0), (-1, 0), (0, -1), (-1, 0),
]


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def echelon(rows):
    pivots = {}
    for row in rows:
        d = {i: x for i, x in enumerate(row) if x}
        while d:
            k = min(d)
            if k not in pivots:
                pivots[k] = {i: x / d[k] for i, x in d.items()}
                break
            c = d[k]
            for i, x in pivots[k].items():
                a = d.get(i, K.zero) - c * x
                if a:
                    d[i] = a
                else:
                    d.pop(i, None)
    return pivots


def null_basis(pivots, n):
    for j in range(n):
        if j in pivots:
            continue
        v = [K.zero] * n
        v[j] = K.one
        for k in sorted(pivots, reverse=True):
            v[k] = -sum((a * v[i] for i, a in pivots[k].items() if v[i]), K.zero)
        yield v


def to_int_mat(rows):
    d = math.lcm(*(int(t.denominator) for row in rows for a in row for t in (a.x, a.y)))
    return (
        np.array([[int(a.x * d) for a in row] for row in rows], dtype=object),
        np.array([[int(a.y * d) for a in row] for row in rows], dtype=object),
        d,
    )


def to_gauss(A):
    r, im, d = A
    return np.array(
        [[K(int(re), int(i_)) / d for re, i_ in zip(ar, ai)] for ar, ai in zip(r, im)],
        dtype=object,
    )


def mat_mul_c(A, B):
    a, b, d = A
    c, e, f = B
    return a @ c - b @ e, a @ e + b @ c, d * f


def transpose_c(A):
    return A[0].T, A[1].T, A[2]


def require_zero_c(X, msg):
    require(not np.any(X[0]) and not np.any(X[1]), msg)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def resolve_p13_paths(p13_dir=None):
    here = os.path.dirname(os.path.abspath(__file__))
    p19_root = os.path.dirname(here)
    if p13_dir is None:
        p13_dir = os.path.join(os.path.dirname(p19_root), "13-sl3-overconvergent-cubic-class-fields")
    src_dir = os.path.join(p13_dir, "src")
    require(os.path.exists(os.path.join(src_dir, "sl3_ultrafast_up.py")), f"Missing Paper 13 sources at {src_dir}")
    for p in (p13_dir, src_dir):
        if p not in sys.path:
            sys.path.insert(0, p)
    return p19_root, p13_dir, src_dir


def resolve_tau_pickle(tau_pkl=None, gp_mod=None, allow_build=False):
    candidates = []
    if tau_pkl is not None:
        candidates.append(tau_pkl)
    else:
        candidates.extend([
            "/tmp/p19_tau2_G0dbl_p3.pkl",
            "/tmp/p13_tau2_G0dbl_p3.pkl",
        ])
    for cand in candidates:
        if cand and os.path.exists(cand):
            got = sha256_file(cand)
            require(
                got == EXPECTED_TAU2_P3_SHA256,
                f"SHA-256 mismatch for {cand}: got {got}, expected {EXPECTED_TAU2_P3_SHA256}",
            )
            with open(cand, "rb") as f:
                return pickle.load(f), cand, got
    if allow_build and gp_mod is not None:
        target = tau_pkl or "/tmp/p19_tau2_G0dbl_p3.pkl"
        gp_mod.CACHE_G0DBL_P3 = target
        pack = gp_mod.build_or_load_G0dbl_p3()
        got = sha256_file(target)
        require(
            got == EXPECTED_TAU2_P3_SHA256,
            f"Built pickle SHA-256 mismatch at {target}: got {got}, expected {EXPECTED_TAU2_P3_SHA256}",
        )
        return pack, target, got
    raise FileNotFoundError(
        "Missing authenticated tau2_G0dbl_p3.pkl (checked /tmp/p19_tau2_G0dbl_p3.pkl and /tmp/p13_tau2_G0dbl_p3.pkl; pass --tau-pkl or --build-tau)."
    )


def zi_gcd(a, b):
    """Exact Gaussian integer Euclidean GCD returning a canonical first-quadrant associate."""
    def norm(z):
        return z[0] * z[0] + z[1] * z[1]

    while b != (0, 0):
        nb = norm(b)
        nr = a[0] * b[0] + a[1] * b[1]
        ni = a[1] * b[0] - a[0] * b[1]
        # Exact nearest integer rounding (zero floats): round(p/q) = (2*p + q) // (2*q) for q > 0
        qr = (2 * nr + nb) // (2 * nb) if nr >= 0 else -((2 * (-nr) + nb) // (2 * nb))
        qi = (2 * ni + nb) // (2 * nb) if ni >= 0 else -((2 * (-ni) + nb) // (2 * nb))
        a, b = b, (a[0] - (qr * b[0] - qi * b[1]), a[1] - (qr * b[1] + qi * b[0]))
    if a == (0, 0):
        return a
    while a[0] <= 0 or a[1] < 0:
        a = (-a[1], a[0])
    return a


def zi_div_exact(a, b):
    nb = b[0] * b[0] + b[1] * b[1]
    nr = a[0] * b[0] + a[1] * b[1]
    ni = a[1] * b[0] - a[0] * b[1]
    require(nr % nb == 0 and ni % nb == 0, f"{a} not divisible by {b} in Z[i]")
    return (nr // nb, ni // nb)


def flint_zi_mat(re_arr, im_arr):
    m, n = re_arr.shape
    rows = []
    for r in range(m):
        rows.append([int(re_arr[r, c]) for c in range(n)] + [-int(im_arr[r, c]) for c in range(n)])
    for r in range(m):
        rows.append([int(im_arr[r, c]) for c in range(n)] + [int(re_arr[r, c]) for c in range(n)])
    return flint.fmpz_mat(rows)


def flint_z_kernel_basis(M_fmpz):
    ns, nullity = M_fmpz.nullspace()
    n = M_fmpz.ncols()
    if nullity == 0:
        return []
    B = flint.fmpz_mat([[ns[i, j] for j in range(nullity)] for i in range(n)])
    H = B.hnf()
    R = flint.fmpz_mat([[H[i, j] for j in range(nullity)] for i in range(nullity)])
    B_sat_q = flint.fmpq_mat(B) * flint.fmpq_mat(R).inv()
    B_sat, den = B_sat_q.numer_denom()
    require(int(den) == 1, f"Saturation denominator {den} != 1")
    H_row = B_sat.transpose().hnf()
    require((M_fmpz * H_row.transpose()).is_zero(), "Saturated kernel check failed")
    return [[int(H_row[i, j]) for j in range(n)] for i in range(nullity)]


def fast_snf_gt1(M):
    H1 = M.hnf()
    nz1 = [r for r in range(H1.nrows()) if any(H1[r, c] != 0 for c in range(H1.ncols()))]
    if not nz1:
        return []
    M1 = flint.fmpz_mat([[H1[r, c] for c in range(H1.ncols())] for r in nz1])
    H2 = M1.transpose().hnf()
    nz2 = [r for r in range(H2.nrows()) if any(H2[r, c] != 0 for c in range(H2.ncols()))]
    M2 = flint.fmpz_mat([[H2[r, c] for c in range(H2.ncols())] for r in nz2])
    return [int(x) for x in M2.snf().entries() if int(x) > 1]


def flint_h2_torsion(ker_z, D2T_mat):
    r = len(ker_z)
    n = len(ker_z[0])
    require(D2T_mat.nrows() == n, "Dimension mismatch in flint_h2_torsion")
    piv_cols = [next(c for c in range(n) if row[c] != 0) for row in ker_z]
    require(len(set(piv_cols)) == r, "Non-unique pivot columns in HNF kernel basis")
    B_piv = flint.fmpq_mat([[ker_z[j][p] for j in range(r)] for p in piv_cols])
    D_piv = flint.fmpq_mat([[D2T_mat[p, k] for k in range(D2T_mat.ncols())] for p in piv_cols])
    Yq = B_piv.solve(D_piv)
    Yz, den = Yq.numer_denom()
    require(int(den) == 1, f"B_sat * Y = D2^T not integral (den={den})")
    B_sat = flint.fmpz_mat([[ker_z[j][i] for j in range(r)] for i in range(n)])
    require(B_sat * Yz == D2T_mat, "B_sat * Y == D2^T verification failed")
    return [int(x) for x in Yz.snf().entries() if int(x) > 1]


def exact_generalized_bernoulli(N, chi_fn):
    """Exact B_{1,chi}, B_{2,chi}, B_{3,chi} over Q(i) as pairs of Fractions."""
    res = {}
    for k, polys in (
        (1, (Fraction(1), Fraction(-1, 2), Fraction(0))),
        (2, (Fraction(1), Fraction(-1), Fraction(1, 6))),
        (3, (Fraction(1), Fraction(-3, 2), Fraction(1, 2))),
    ):
        acc_r = Fraction(0)
        acc_i = Fraction(0)
        for a in range(N):
            cr, ci = chi_fn(a)
            if cr == 0 and ci == 0:
                continue
            x = Fraction(a, N)
            if k == 1:
                bk = x - Fraction(1, 2)
            elif k == 2:
                bk = x * x - x + Fraction(1, 6)
            else:
                bk = x * x * x - Fraction(3, 2) * x * x + Fraction(1, 2) * x
            term = Fraction(N ** (k - 1)) * bk
            acc_r += cr * term
            acc_i += ci * term
        res[f"B{k}"] = [[int(acc_r.numerator), int(acc_r.denominator)], [int(acc_i.numerator), int(acc_i.denominator)]]
    return res


def build_explicit_cusp_torus(su):
    """Construct Z_cusp^{univ} explicitly on W_3 from u_1 = I + E_{21}, v_1 = I + E_{31} without floats."""
    u1 = ((1, 0, 0), (1, 1, 0), (0, 0, 1))
    v1 = ((1, 0, 0), (0, 1, 0), (1, 0, 1))
    v0 = su.V0_KEY
    vu1, _ = su.act_cell(6, u1, v0)
    vv1, _ = su.act_cell(6, v1, v0)

    # Collect 1-cells incident to a vertex directly via rank-3 5-subsets of its 6 rays.
    def find_path(src, dst):
        parent = {src: None}
        q = [src]
        idx = 0
        while idx < len(q):
            cur = q[idx]
            idx += 1
            if cur == dst:
                break
            from itertools import combinations
            for comb in combinations(cur, 5):
                if su.rank3(comb):
                    ek = tuple(sorted(comb))
                    bdy = su.partial_W1({ek: 1})
                    if cur in bdy:
                        other = next(vk for vk in bdy if vk != cur)
                        if other not in parent:
                            parent[other] = (cur, ek, int(bdy[other]))
                            q.append(other)
        require(dst in parent, f"No edge path found from {src} to {dst}")
        chain = defaultdict(int)
        cur = dst
        while parent[cur] is not None:
            prev, ek, sgn_to_cur = parent[cur]
            chain[ek] += sgn_to_cur  # partial(ek) contains +1*cur if sgn_to_cur==1, else -1*cur
            cur = prev
        chain = {k: v for k, v in chain.items() if v != 0}
        require(su.partial_W1(chain) == {src: -1, dst: 1}, "Explicit BFS edge path boundary check failed")
        return chain

    g_u = find_path(v0, vu1)
    g_v = find_path(v0, vv1)

    def act_chain(k, mat, ch):
        out = defaultdict(int)
        for cell, coef in ch.items():
            img, sgn = su.act_cell(k, mat, cell)
            out[img] += coef * sgn
        return {c: v for c, v in out.items() if v != 0}

    def add_chains(*items):
        out = defaultdict(int)
        for mult, ch in items:
            for c, v in ch.items():
                out[c] += mult * v
        return {c: v for c, v in out.items() if v != 0}

    d_sq = add_chains((1, g_u), (1, act_chain(5, u1, g_v)), (-1, act_chain(5, v1, g_u)), (-1, g_v))
    require(su.partial_W1(d_sq) == {}, "Commutator loop d_sq is not closed")

    # Find exact single-face integer filling sigma_1 in star of v0
    from itertools import combinations
    sig1_cell = None
    sig1_sign = None
    cand_verts = {v0, vu1, vv1}
    for ek in d_sq:
        cand_verts.update(su.partial_W1({ek: 1}).keys())
    checked_faces = set()
    for vk in cand_verts:
        for comb in combinations(vk, 4):
            if not su.rank3(comb):
                continue
            fk = tuple(sorted(comb))
            if fk in checked_faces:
                continue
            checked_faces.add(fk)
            fb = su.partial_W2({fk: 1})
            if fb == d_sq:
                sig1_cell, sig1_sign = fk, 1
                break
            if {k: -v for k, v in fb.items()} == d_sq:
                sig1_cell, sig1_sign = fk, -1
                break
        if sig1_cell is not None:
            break
    require(sig1_cell is not None, "Could not find single integer face filling commutator loop d_sq")
    require(su.partial_W2({sig1_cell: sig1_sign}) == d_sq, "Single-face filling check failed")

    # Translate by u1^a v1^b (0 <= a, b < 3) to obtain Z_cusp^{univ}
    Z_univ = defaultdict(int)
    for a in range(3):
        for b in range(3):
            g = ((1, 0, 0), (a, 1, 0), (b, 0, 1))
            img, sgn = su.act_cell(4, g, sig1_cell)
            Z_univ[img] += sig1_sign * sgn
    Z_univ = {c: v for c, v in Z_univ.items() if v != 0}
    require(len(Z_univ) == 9, f"Expected 9 faces in Z_univ, got {len(Z_univ)}")
    z_univ_bdy = {k: v for k, v in su.partial_W2(Z_univ).items() if v != 0}
    require(len(z_univ_bdy) == 22, f"Expected 22 boundary edges for Z_univ in W_3, got {len(z_univ_bdy)}")

    return {
        "u1": [list(r) for r in u1],
        "v1": [list(r) for r in v1],
        "g_u": [{"edge": [list(x) for x in ek], "coeff": v} for ek, v in sorted(g_u.items())],
        "g_v": [{"edge": [list(x) for x in ek], "coeff": v} for ek, v in sorted(g_v.items())],
        "commutator_num_edges": len(d_sq),
        "sigma1_face": [list(x) for x in sig1_cell],
        "sigma1_coeff": sig1_sign,
        "z_univ_num_faces": len(Z_univ),
        "z_univ_boundary_num_edges": len(z_univ_bdy),
    }, Z_univ


def certify_level(N, su, gp, pack, Z_univ):
    def chi(a):
        return (gp.chi_odd_quad(a, N), 0) if N == 11 else CHI_TAB_13[a % 13]

    def cos(g):
        return gp.canon_mod_N(g[0], N)[0], gp.coset_G0dbl3(g)

    gens = [
        ((1, 1, 0), (0, 1, 0), (0, 0, 1)),
        ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
        ((0, 1, 0), (-1, 0, 0), (0, 0, 1)),
    ]
    reps = {cos(su.I3): su.I3}
    queue = [su.I3]
    while queue:
        g = queue.pop()
        for h in gens:
            a = su.mat_mul(g, h)
            key = cos(a)
            if key not in reps:
                reps[key] = a
                queue.append(a)
    require(len(reps) == (1 + N + N * N) * 13, "Unexpected coset count for Gamma_0'(N) cap Gamma_0''(3)")
    tr_reps = [g for (row, _), g in reps.items() if row == (1, 0, 0)]
    require(len(tr_reps) == 13, "Unexpected Tr representatives count")

    cells, lookup = {}, {}
    total_counts = {}
    stab_orders = {}
    for k in (6, 5, 4, 3):
        dim = 6 - k
        cells[k] = []
        sh = Counter()
        tot = 0
        for typ, (rep, stab) in enumerate(su.ORBITS[k]):
            for hkey, h in reps.items():
                if (k, typ, hkey) in lookup:
                    continue
                tot += 1
                cell = su.act_cell(k, h, rep)[0]
                hs = [su.mat_mul(h, s) for s in stab]
                fix = [su.mat_mul(a, su.mat_inv_sl3(h)) for a in hs if cos(a) == hkey]
                order = len(fix)
                require(24 % order == 0, f"Stabilizer order {order} does not divide 24")
                sh[order] += 1
                survives = all(chi(a[0][0]) == (su.act_cell(k, a, cell)[1], 0) for a in fix)
                idx = None
                if survives:
                    idx = len(cells[k])
                    cells[k].append(cell)
                for a in hs:
                    lookup[k, typ, cos(a)] = (idx, su.mat_inv_sl3(a), su.act_cell(k, a, rep)[1])
        total_counts[str(dim)] = {"total": tot, "surviving": len(cells[k])}
        stab_orders[str(dim)] = {str(o): sh[o] for o in sorted(sh)}

    def decode(k, typ, g, sign):
        j, hinv, s = lookup[k, typ, cos(g)]
        a = sum(g[0][l] * hinv[l][0] for l in range(3))
        u, v = chi(a)
        return j, s * sign * u, s * sign * v

    def empty(m, n, d=1):
        return np.zeros((m, n), dtype=object), np.zeros((m, n), dtype=object), d

    def differential(k, bdry):
        A = empty(len(cells[k]), len(cells[k + 1]))
        for i, cell in enumerate(cells[k]):
            for face, c in bdry(cell).items():
                j, u, v = decode(k + 1, *su.canon_rep(k + 1, face))
                if j is not None:
                    A[0][i, j] += int(c) * u
                    A[1][i, j] += int(c) * v
        return A

    D1 = differential(4, lambda f: su.partial_W2({f: 1}))
    D2 = differential(3, su.partial_W3_single)
    require_zero_c(mat_mul_c(D2, D1), "Chain complex failure D2 * D1 != 0")
    n1, n2, n3 = len(cells[5]), len(cells[4]), len(cells[3])

    tau = pack["tau_2"]
    den = math.lcm(*(c.denominator for orbit in tau for chain in orbit for c in chain.values()))
    canon = [
        [[(*su.canon_rep(4, f), int(den * c)) for f, c in chain.items() if c] for chain in orbit]
        for orbit in tau
    ]
    U, T = empty(n2, n2, den), empty(n2, n2)
    for i, cell in enumerate(cells[4]):
        typ, g, _ = su.canon_rep(4, cell)
        ix, s = pack["cell_to_orb3"][4][typ, gp.coset_G0dbl3(g)]
        _, a, rep, _ = pack["orbits_3"][4][ix]
        g3 = su.mat_mul(g, su.mat_inv_sl3(su.mat_mul(a, s)))
        _, sign = su.act_cell(4, g3, rep)
        for r, chain in enumerate(canon[ix]):
            _, gr = gp.hecke_action_U3dbl(g3, r)
            for typ2, b, t, c in chain:
                j, u, v = decode(4, typ2, su.mat_mul(gr, b), t * sign)
                if j is not None:
                    U[0][i, j] += c * u
                    U[1][i, j] += c * v
        for a_mat in tr_reps:
            c_cell, t = su.act_cell(4, a_mat, cell)
            j, u, v = decode(4, *su.canon_rep(4, c_cell))
            w, y = chi(a_mat[0][0])
            if j is not None:
                T[0][i, j] += t * (u * w + v * y)
                T[1][i, j] += t * (v * w - u * y)

    # Cohomology basis and induced U, T (chain-map checks on im(D1) and ker(D2))
    D2_g = to_gauss(D2)
    D1_g = to_gauss(D1)
    A_ech = echelon(D2_g)
    free = [j for j in range(n2) if j not in A_ech]
    B_ech = echelon(D1_g[free, :].T)
    dual = []
    for row in null_basis(B_ech, len(free)):
        a = [K.zero] * n2
        for j, c in zip(free, row):
            a[j] = c
        dual.append(a)
    basis = [v for j, v in enumerate(null_basis(A_ech, n2)) if j not in B_ech]
    L, R = to_int_mat(dual), transpose_c(to_int_mat(basis))
    h = len(basis)
    require(
        np.array_equal(to_gauss(mat_mul_c(L, R)), np.eye(h, dtype=int) * K.one),
        "L * R != I in cohomology check",
    )
    require_zero_c(mat_mul_c(D2, R), "Basis D2 * R != 0")
    require_zero_c(mat_mul_c(L, D1), "Dual basis L * D1 != 0")

    def induced_op(op, name):
        M = mat_mul_c(op, D1)
        require_zero_c(mat_mul_c(D2, M), f"Cochain stability D2 * ({name} * D1) != 0")
        require_zero_c(mat_mul_c(L, M), f"Coboundary invariance L * ({name} * D1) != 0")
        X = mat_mul_c(op, R)
        require_zero_c(mat_mul_c(D2, X), f"Cocycle stability D2 * ({name} * R) != 0")
        return to_gauss(mat_mul_c(L, X))

    u_H = induced_op(U, "U")
    t_H = induced_op(T, "T")
    require(not np.any(t_H @ t_H - 13 * t_H), "T^2 != 13 T on H^2")

    I_h = np.eye(h, dtype=object) * K.one
    null_u = list(null_basis(echelon(u_H - I_h), h))
    null_h = list(null_basis(echelon(np.vstack([u_H - I_h, t_H])), h))
    require(len(null_u) == 1 and len(null_h) == 1, f"Expected 1D fixed eigenline, got {len(null_u)}, {len(null_h)}")

    # Cochain-level ker(D2) cap ker(U - I) dimension via FLINT exact integer matrix
    rows_coch = []
    for ar, ai, dn in [D2, (U[0] - U[2] * np.eye(n2, dtype=object), U[1], U[2])]:
        if N == 11:
            require(not np.any(ai), "Unexpected imaginary part for N=11")
            for r in range(ar.shape[0]):
                rows_coch.append([int(ar[r, c]) for c in range(n2)])
        else:
            for r in range(ar.shape[0]):
                rows_coch.append([int(ar[r, c]) for c in range(n2)] + [-int(ai[r, c]) for c in range(n2)])
                rows_coch.append([int(ai[r, c]) for c in range(n2)] + [int(ar[r, c]) for c in range(n2)])
    M_coch = flint.fmpz_mat(rows_coch)
    rank_coch = int(M_coch.rank())
    coch_dim = (n2 - rank_coch) if N == 11 else ((2 * n2 - rank_coch) // 2)
    require(coch_dim == 1, f"Expected cochain-level ker(D2) cap ker(U-I) dim == 1, got {coch_dim}")

    # Rational H^2 eigenline representative -> coordinate-primitive integral representative
    phi_h2 = to_gauss(R) @ np.array(null_h[0], dtype=object)
    den_p = math.lcm(
        *(math.lcm(int(a.x.denominator), int(a.y.denominator)) for a in phi_h2)
    )
    phi_re0 = [int((phi_h2[i] * den_p).x) for i in range(n2)]
    phi_im0 = [int((phi_h2[i] * den_p).y) for i in range(n2)]
    g_phi = (0, 0)
    for re_i, im_i in zip(phi_re0, phi_im0):
        if re_i or im_i:
            g_phi = zi_gcd(g_phi, (re_i, im_i))
    ng = g_phi[0] ** 2 + g_phi[1] ** 2
    phi_re = [(re_i * g_phi[0] + im_i * g_phi[1]) // ng for re_i, im_i in zip(phi_re0, phi_im0)]
    phi_im = [(im_i * g_phi[0] - re_i * g_phi[1]) // ng for re_i, im_i in zip(phi_re0, phi_im0)]

    # Project Z_cusp to surviving 2-chains and verify exact cycle D1^T z_cusp == 0
    z_re = [0] * n2
    z_im = [0] * n2
    for cell, coef in Z_univ.items():
        typ, g, sgn = su.canon_rep(4, cell)
        j, u, v = decode(4, typ, g, sgn)
        if j is not None:
            z_re[j] += coef * u
            z_im[j] += coef * v
    require(all(v == 0 for v in z_im), "Expected real integer projected Z_cusp cycle since u1, v1 in Gamma_0'(N)")
    chk_d1_re = np.array(z_re, dtype=object) @ D1[0]
    chk_d1_im = np.array(z_re, dtype=object) @ D1[1]
    require(not np.any(chk_d1_re) and not np.any(chk_d1_im), "Projected Z_cusp is not a closed cellular 2-cycle")

    # Raw pairing <phi_coord_prim, Z_cusp>
    raw_cusp = (
        sum(phi_re[i] * z_re[i] for i in range(n2)),
        sum(phi_im[i] * z_re[i] for i in range(n2)),
    )

    # Verify primitive integral cocycle phi satisfies D2 * phi == 0, (U - I) * phi in im(D1) (rational), and Tr * phi in im(D1),
    # compute exact reduced denominator of (U - I) * phi, and prove via full column rank of [D2; U - I; L]
    # that (ker D2 cap ker(U - I)) cap ker(L) = 0.
    phi_vec = (
        np.array(phi_re, dtype=object).reshape(n2, 1),
        np.array(phi_im, dtype=object).reshape(n2, 1),
        1,
    )
    require_zero_c(mat_mul_c(D2, phi_vec), "Exact primitive cochain D2 * phi != 0")
    u_phi = mat_mul_c(U, phi_vec)
    u_diff = (u_phi[0] - U[2] * phi_vec[0], u_phi[1] - U[2] * phi_vec[1], u_phi[2])
    require_zero_c(mat_mul_c(L, u_diff), "Exact primitive cochain (U - I) * phi != 0 in H^2")
    require_zero_c(mat_mul_c(L, mat_mul_c(T, phi_vec)), "Exact primitive cochain Tr * phi != 0 in H^2")
    ud_re = [int(x) for x in u_diff[0].flat]
    ud_im = [int(x) for x in u_diff[1].flat]
    g_ud = math.gcd(int(u_diff[2]), *(ud_re + ud_im))
    red_den_u_diff = int(u_diff[2]) // g_ud
    require(red_den_u_diff == 96, f"Expected reduced (U - I) phi denominator 96 at N={N}, got {red_den_u_diff}")
    rows_coch_L = list(rows_coch)
    if N == 11:
        require(not np.any(L[1]), "Unexpected imaginary part in L at N=11")
        for r in range(L[0].shape[0]):
            rows_coch_L.append([int(L[0][r, c]) for c in range(n2)])
        rank_coch_L = int(flint.fmpz_mat(rows_coch_L).rank())
        require(rank_coch_L == n2, f"Expected full rank {n2} for [D2; U-I; L] at N=11, got {rank_coch_L}")
    else:
        for r in range(L[0].shape[0]):
            rows_coch_L.append([int(L[0][r, c]) for c in range(n2)] + [-int(L[1][r, c]) for c in range(n2)])
            rows_coch_L.append([int(L[1][r, c]) for c in range(n2)] + [int(L[0][r, c]) for c in range(n2)])
        rank_coch_L = int(flint.fmpz_mat(rows_coch_L).rank())
        require(rank_coch_L == 2 * n2, f"Expected full rank {2 * n2} for [D2; U-I; L] at N=13, got {rank_coch_L}")

    # Integral Z-saturation & SNF certificates via FLINT
    D1T_re = D1[0].T
    D1T_im = D1[1].T
    if N == 11:
        require(not np.any(D1T_im) and not np.any(phi_im), "Expected purely rational matrices at N=11")
        M_d1t = flint.fmpz_mat([[int(x) for x in row] for row in D1T_re])
        D2T_mat = flint.fmpz_mat([[int(x) for x in row] for row in D2[0].T])
        ker_z = flint_z_kernel_basis(M_d1t)
        h2_tor = flint_h2_torsion(ker_z, D2T_mat)
        require(h2_tor == [], f"Expected torsion-free H_2(C_surv) at N=11, got {h2_tor}")
        snf_d1t = fast_snf_gt1(M_d1t)
        snf_d2t = fast_snf_gt1(D2T_mat)
        require(snf_d1t == [2] * 14, f"Expected N=11 SNF(D1^T) == 2^14, got {snf_d1t}")
        require(snf_d2t == [], f"Expected N=11 SNF(D2^T) == [], got {snf_d2t}")

        # Period content ideal from [D1 | phi]
        D1_aug = flint.fmpz_mat(n2, n1 + 1)
        for r in range(n2):
            for c in range(n1):
                D1_aug[r, c] = int(D1[0][r, c])
            D1_aug[r, n1] = int(phi_re[r])
        snf_aug = fast_snf_gt1(D1_aug)
        require(snf_aug == [2] * 14 + [28], f"Expected N=11 augmented SNF 2^14 + [28], got {snf_aug}")
        c_gen = [28, 0]
        # Canonicalize Phi_11^prim sign by Z_cusp period == -24
        sat_cusp = (raw_cusp[0] // 28, 0)
        if sat_cusp[0] == 24:
            # Flip coordinate-primitive sign to fix canonical orientation
            phi_re = [-x for x in phi_re]
            raw_cusp = (-raw_cusp[0], 0)
            sat_cusp = (-24, 0)
        require(sat_cusp == (-24, 0), f"Unexpected N=11 saturated cusp period: {sat_cusp}")
        periods_all = [sum(z[j] * phi_re[j] for j in range(n2)) for z in ker_z]
        require(math.gcd(*periods_all) == 28, "N=11 Z_2^surv periods gcd != 28")
        # Certify 96 * (U - I) phi lies in the integral image of D1 via FLINT HNF row equality
        scale11 = int(u_diff[2]) // 96
        w_96 = [int(x) // scale11 for x in ud_re]
        d1_rows_11 = [[int(D1[0][r, c]) for r in range(n2)] for c in range(n1)]
        hnf_d1_11 = flint.fmpz_mat(d1_rows_11).hnf()
        hnf_d1_11_aug = flint.fmpz_mat(d1_rows_11 + [w_96]).hnf()
        nz_base = [[int(hnf_d1_11[r, c]) for c in range(n2)] for r in range(n1) if any(hnf_d1_11[r, c] != 0 for c in range(n2))]
        nz_aug = [[int(hnf_d1_11_aug[r, c]) for c in range(n2)] for r in range(n1 + 1) if any(hnf_d1_11_aug[r, c] != 0 for c in range(n2))]
        require(nz_base == nz_aug, "96 * (U - I) phi_11 does not lie in integral im(D1)")
        coboundary_96_integral = True
        primitivity_witness = None
        for idx_i in range(len(periods_all)):
            if periods_all[idx_i] == 0:
                continue
            for idx_j in range(idx_i + 1, len(periods_all)):
                if periods_all[idx_j] == 0:
                    continue
                if math.gcd(periods_all[idx_i], periods_all[idx_j]) == 28:
                    raw_i = (periods_all[idx_i], 0)
                    raw_j = (periods_all[idx_j], 0)
                    sat_i = (periods_all[idx_i] // 28, 0)
                    sat_j = (periods_all[idx_j] // 28, 0)
                    require(zi_gcd(sat_i, sat_j) == (1, 0), "N=11 primitivity witness gcd != 1")
                    primitivity_witness = {
                        "ker_z_indices": [idx_i, idx_j],
                        "raw_periods_Zi": [list(raw_i), list(raw_j)],
                        "saturated_periods_Zi": [list(sat_i), list(sat_j)],
                        "gcd_saturated_Zi": [1, 0],
                    }
                    break
            if primitivity_witness is not None:
                break
        require(primitivity_witness is not None, "Could not locate two N=11 basis cycles generating (28)")
        norm_unit_used = [28, 0]
        rank_d1_Z = len(B_ech)
        rank_d2_Z = len(A_ech)
        rank_z2_Z = len(ker_z)
        free_rank_h2_Z = h
    else:
        M_d1t = flint_zi_mat(D1T_re, D1T_im)
        D2T_mat = flint_zi_mat(D2[0].T, D2[1].T)
        ker_z = flint_z_kernel_basis(M_d1t)
        h2_tor = flint_h2_torsion(ker_z, D2T_mat)
        require(h2_tor == [], f"Expected torsion-free H_2(C_surv) at N=13, got {h2_tor}")
        snf_d1t = fast_snf_gt1(M_d1t)
        snf_d2t = fast_snf_gt1(D2T_mat)
        require(snf_d1t == [2] * 34, f"Expected N=13 SNF(D1^T) == 2^34, got {snf_d1t}")
        require(snf_d2t == [], f"Expected N=13 SNF(D2^T) == [], got {snf_d2t}")

        # Period content ideal from realified [D1 | phi, i*phi]
        D1_real = flint_zi_mat(D1[0], D1[1])
        Phi_real = flint_zi_mat(
            np.array(phi_re, dtype=object).reshape(n2, 1),
            np.array(phi_im, dtype=object).reshape(n2, 1),
        )
        D1_aug = flint.fmpz_mat(2 * n2, 2 * n1 + 2)
        for r in range(2 * n2):
            for c in range(2 * n1):
                D1_aug[r, c] = D1_real[r, c]
            D1_aug[r, 2 * n1] = Phi_real[r, 0]
            D1_aug[r, 2 * n1 + 1] = Phi_real[r, 1]
        snf_aug = fast_snf_gt1(D1_aug)
        require(snf_aug == [2] * 34 + [8, 16], f"Expected N=13 augmented SNF 2^34 + [8, 16], got {snf_aug}")
        c_gen = [8, 8]

        # Check all Z_2^surv pairings generate (8 + 8i)
        periods_zi = []
        for z in ker_z:
            zr, zi_v = z[:n2], z[n2:]
            pr = sum(zr[j] * phi_re[j] - zi_v[j] * phi_im[j] for j in range(n2))
            pi_ = sum(zr[j] * phi_im[j] + zi_v[j] * phi_re[j] for j in range(n2))
            if pr or pi_:
                periods_zi.append((pr, pi_))
        g_per = (0, 0)
        for p in periods_zi:
            g_per = zi_gcd(g_per, p)
        require(g_per == (8, 8), f"Unexpected N=13 Z_2^surv period ideal generator: {g_per}")

        # Fix canonical orientation unit so Phi_13^prim gives <Phi_13^prim, Z_cusp> = -144 - 24i
        norm_unit_used = [-8, -8]
        sat_target = (-144, -24)
        # Rotate raw_cusp / norm_unit_used by u in {1, -1, i, -i} to match sat_target
        found_u = None
        for u in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            rc = (
                u[0] * raw_cusp[0] - u[1] * raw_cusp[1],
                u[0] * raw_cusp[1] + u[1] * raw_cusp[0],
            )
            if zi_div_exact(rc, tuple(norm_unit_used)) == sat_target:
                found_u = u
                break
        require(found_u is not None, f"Could not orient raw_cusp={raw_cusp} to {sat_target} via -8-8i")
        if found_u != (1, 0):
            phi_re_new = [found_u[0] * r - found_u[1] * im for r, im in zip(phi_re, phi_im)]
            phi_im_new = [found_u[0] * im + found_u[1] * r for r, im in zip(phi_re, phi_im)]
            phi_re, phi_im = phi_re_new, phi_im_new
            raw_cusp = (
                found_u[0] * raw_cusp[0] - found_u[1] * raw_cusp[1],
                found_u[0] * raw_cusp[1] + found_u[1] * raw_cusp[0],
            )
        sat_cusp = zi_div_exact(raw_cusp, tuple(norm_unit_used))
        require(sat_cusp == (-144, -24), f"Unexpected N=13 sat_cusp: {sat_cusp}")

        # Locate first pair of Z_2^surv HNF basis cycles whose periods generate (8 + 8i), i.e., saturated gcd = 1
        primitivity_witness = None
        nz_cycles = []
        for idx_z, z_row in enumerate(ker_z):
            zr, zi_v = z_row[:n2], z_row[n2:]
            pr = sum(zr[j] * phi_re[j] - zi_v[j] * phi_im[j] for j in range(n2))
            pi_ = sum(zr[j] * phi_im[j] + zi_v[j] * phi_re[j] for j in range(n2))
            if pr == 0 and pi_ == 0:
                continue
            sat_pair = zi_div_exact((pr, pi_), tuple(norm_unit_used))
            nz_cycles.append((idx_z, (pr, pi_), sat_pair))
            for prev_idx, prev_raw, prev_sat in nz_cycles[:-1]:
                if zi_gcd(prev_sat, sat_pair) == (1, 0):
                    require(zi_gcd(prev_raw, (pr, pi_)) == tuple(c_gen), "N=13 raw periods gcd != (8, 8)")
                    primitivity_witness = {
                        "ker_z_indices": [prev_idx, idx_z],
                        "raw_periods_Zi": [list(prev_raw), [pr, pi_]],
                        "saturated_periods_Zi": [list(prev_sat), list(sat_pair)],
                        "gcd_saturated_Zi": [1, 0],
                    }
                    break
            if primitivity_witness is not None:
                break
        require(primitivity_witness is not None, "Could not locate two N=13 basis cycles generating (8 + 8i)")
        rank_d1_Z = int(D1_real.rank())
        rank_d2_Z = int(flint_zi_mat(D2[0], D2[1]).rank())
        rank_z2_Z = len(ker_z)
        free_rank_h2_Z = 2 * h
        # Certify 96 * (U - I) phi lies in the integral image of D1 via FLINT HNF row equality
        scale13 = int(u_diff[2]) // 96
        w_96_13 = [int(x) // scale13 for x in ud_re] + [int(x) // scale13 for x in ud_im]
        d1_cols_real = D1_real.transpose()
        d1_rows_13 = [[int(d1_cols_real[r, c]) for c in range(2 * n2)] for r in range(2 * n1)]
        hnf_d1_13 = d1_cols_real.hnf()
        hnf_d1_13_aug = flint.fmpz_mat(d1_rows_13 + [w_96_13]).hnf()
        nz_base = [[int(hnf_d1_13[r, c]) for c in range(2 * n2)] for r in range(2 * n1) if any(hnf_d1_13[r, c] != 0 for c in range(2 * n2))]
        nz_aug = [[int(hnf_d1_13_aug[r, c]) for c in range(2 * n2)] for r in range(2 * n1 + 1) if any(hnf_d1_13_aug[r, c] != 0 for c in range(2 * n2))]
        require(nz_base == nz_aug, "96 * (U - I) phi_13 does not lie in integral im(D1)")
        coboundary_96_integral = True

    bern = exact_generalized_bernoulli(N, chi)
    print(f"Certified level N={N}: H2_dim={h}, H2_tor={h2_tor}, c_gen={c_gen}, sat_cusp={sat_cusp}, snf_d1t_len={len(snf_d1t)}", flush=True)
    return {
        "N": N,
        "counts": total_counts,
        "stabilizer_orders_div_24": True,
        "stabilizer_order_histograms": stab_orders,
        "rank_D1_Z": rank_d1_Z,
        "rank_D2_Z": rank_d2_Z,
        "rank_Z2_surv_Z": rank_z2_Z,
        "free_rank_H2_Z": free_rank_h2_Z,
        "dim_H2_Qchi": h,
        "dim_ker_U_minus_1_in_H2": len(null_u),
        "dim_joint_ker_in_H2": len(null_h),
        "dim_ker_D2_cap_ker_U_minus_1_cochain": coch_dim,
        "coboundary_U_minus_I_reduced_den": red_den_u_diff,
        "coboundary_96_in_integral_im_D1": coboundary_96_integral,
        "nonunit_SNF_D1T": snf_d1t,
        "nonunit_SNF_D2T": snf_d2t,
        "H2_surv_torsion": h2_tor,
        "period_ideal_augmented_nonunit_SNF": snf_aug,
        "period_ideal_generator_Zi": c_gen,
        "period_ideal_norm": abs(c_gen[0]) if N == 11 else (c_gen[0] ** 2 + c_gen[1] ** 2),
        "normalization_divisor_Zi": norm_unit_used,
        "z_cusp_nonzero": [{"index": i, "coeff": z_re[i]} for i in range(n2) if z_re[i]],
        "z_cusp_is_cycle": True,
        "cusp_period_raw_Zi": list(raw_cusp),
        "cusp_period_saturated_Zi": list(sat_cusp),
        "primitivity_witness": primitivity_witness,
        "bernoulli": bern,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--p13-dir", default=None)
    ap.add_argument("--tau-pkl", default=None)
    ap.add_argument("--build-tau", action="store_true")
    ap.add_argument("--out-json", default=None)
    args = ap.parse_args()

    p19_root, p13_dir, src_dir = resolve_p13_paths(args.p13_dir)
    import sl3_ultrafast_up as su
    import sl3_g0dbl_u3_probe as gp

    pack, tau_path, tau_sha = resolve_tau_pickle(args.tau_pkl, gp, allow_build=args.build_tau)
    torus_meta, Z_univ = build_explicit_cusp_torus(su)

    res11 = certify_level(11, su, gp, pack, Z_univ)
    res13 = certify_level(13, su, gp, pack, Z_univ)

    cert = {
        "inputs": {
            "tau2_G0dbl_p3_sha256": tau_sha,
        },
        "universal_W3": {
            "stabilizer_orders": {
                str(6 - k): sorted(set(len(st) for _, st in su.ORBITS[k]))
                for k in (6, 5, 4, 3)
            },
            "all_stabilizer_orders_div_24": True,
        },
        "cusp_torus_construction": torus_meta,
        "levels": {
            "11": res11,
            "13": res13,
        },
        "stabilized_eisenstein_identities": {
            "kappa_factor": [-8, 3],
            "level11_prop_ratio_Q": [1, 2],
            "level13_prop_ratio_Zi_over_2": [2, -3],
            "level11_kappa_period_ideal_Z": [2, 0],
            "level13_kappa_period_ideal_num_den_Zi": [[2, 0], [2, -3]],
        },
    }

    out_path = args.out_json or os.path.join(p19_root, "results", "paper19_certificates.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")
    print(f"Wrote {out_path} (SHA-256: {sha256_file(out_path)})")


if __name__ == "__main__":
    main()
