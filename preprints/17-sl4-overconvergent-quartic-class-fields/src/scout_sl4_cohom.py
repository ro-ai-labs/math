#!/usr/bin/env python3
"""
Build the EXACT SL_4(Z)-equivariant cellular cochain complex C^*(W_4) (dims k = 0..6,
dual to Voronoi cones of dims d = 10..4), verify delta^{k+1} o delta^k = 0 identically,
check H^*(SL_4(Z), Q), and compute H^*(Gamma_0'(N), Q(chi)) for small N and even chi!
"""
import itertools
import os
import pickle
import time
from collections import defaultdict
import numpy as np
import flint

from scout_sl4_voronoi import (
    sym_vec, canon_ray, det4,
    get_A4_rays_and_auts, get_D4_rays_and_auts, get_D4_faces,
    collapse_by_perms, find_gl4_equiv_fast, compute_auts_fast
)


_I4_INT = np.eye(4, dtype=int)


def _aut_sort_key(M):
    """Deterministic identity-first minimal-norm sort key for SL_4(Z) matrices."""
    return (int(np.sum((M - _I4_INT) ** 2)), int(np.max(np.abs(M))), tuple(int(x) for x in M.ravel()))


def _exact_solve_rows(B_rows, target_rows):
    """Exact rational solve T * B = target (returns flint.fmpq_mat T of shape (len(target), len(B)))."""
    d = len(B_rows)
    # Pick d linearly independent columns of B_rows (d x 10)
    cols = []
    for c in range(10):
        cand = cols + [c]
        if flint.fmpz_mat([[int(B_rows[r][cc]) for cc in cand] for r in range(d)]).rank() > len(cols):
            cols.append(c)
        if len(cols) == d:
            break
    assert len(cols) == d
    B_sq = flint.fmpq_mat([[int(B_rows[r][c]) for c in cols] for r in range(d)])
    Y_sq = flint.fmpq_mat([[int(target_rows[r][c]) for c in cols] for r in range(len(target_rows))])
    T = Y_sq * B_sq.inv()
    # Verify exact equality across ALL 10 columns!
    B_full = flint.fmpq_mat([[int(B_rows[r][c]) for c in range(10)] for r in range(d)])
    Y_full = flint.fmpq_mat([[int(target_rows[r][c]) for c in range(10)] for r in range(len(target_rows))])
    assert T * B_full == Y_full, "Target rows not in exact rational span of B!"
    return T


def _exact_inv_int(M):
    """Exact integer inverse of unimodular 4x4 matrix M (asserts det(M) == +-1)."""
    Mf = flint.fmpz_mat([[int(M[i, j]) for j in range(4)] for i in range(4)])
    detM = int(Mf.det())
    assert abs(detM) == 1
    Mi = flint.fmpq_mat(Mf).inv()
    res = np.array([[int(Mi[i, j].p) for j in range(4)] for i in range(4)], dtype=int)
    assert np.array_equal(M @ res, np.eye(4, dtype=int))
    return res


def cone_basis(rays, d):
    """Pick deterministic exact basis of span{v*v^T : v in rays} of size d (returns indices, integer matrix)."""
    sv = [sym_vec(v) for v in rays]
    bidx = []
    for i in range(len(sv)):
        cand = bidx + [i]
        if flint.fmpz_mat([sv[idx] for idx in cand]).rank() > len(bidx):
            bidx.append(i)
        if len(bidx) == d:
            break
    assert len(bidx) == d
    return bidx, np.array([sv[idx] for idx in bidx], dtype=int)


def cone_orient_sign(rays1, bidx1, B1, M, rays2, bidx2, B2):
    """Exact rational orientation sign det(T) in {+1, -1} of M on span{v*v^T}."""
    sv_img = [sym_vec(tuple((M @ np.array(rays1[i], dtype=int)).tolist())) for i in bidx1]
    T = _exact_solve_rows(B2, sv_img)
    detT = T.det()
    assert detT != 0
    return 1 if int(detT.p) > 0 else -1


def facet_outward_sign(parent_rays, parent_bidx, parent_B, facet_rays, facet_bidx, facet_B):
    """Exact rational induced boundary orientation sign in {+1, -1} of a (d-1)-facet in a d-cone."""
    fset = set(facet_rays)
    extra = [v for v in parent_rays if v not in fset]
    assert len(extra) >= 1
    signs = set()
    facet_rows = [[int(x) for x in row] for row in facet_B]
    for v in extra:
        mat = [list(sym_vec(v))] + facet_rows
        T = _exact_solve_rows(parent_B, mat)
        detT = T.det()
        assert detT != 0
        signs.add(1 if int(detT.p) > 0 else -1)
    assert len(signs) == 1, f"Inconsistent facet half-space signs: {signs}"
    return min(signs)


def build_W4_complex():
    t0 = time.time()
    A4, auts_A4, perms_A4 = get_A4_rays_and_auts()
    D4, auts_D4, perms_D4 = get_D4_rays_and_auts()
    faces_A4 = {r: [frozenset(c) for c in itertools.combinations(range(10), r)] for r in range(1, 11)}
    faces_D4 = get_D4_faces(D4)

    # Collect SL_4(Z) orbits for d = 10..4 (W_4 cell dim k = 10 - d = 0..6)
    orbits = {}  # d -> list of dicts {rays, bidx, B, sl_auts, ori_signs}
    CANON_D4_WALL = frozenset({0, 2, 4, 6, 7, 8, 9, 10, 11})
    CANON_A4D4_WALL = frozenset({0, 2, 3, 4, 5, 6, 7, 8, 11})
    for d in range(10, 3, -1):
        a4_wr = [f for f in faces_A4[d] if flint.fmpz_mat([list(A4[i]) for i in sorted(f)]).rank() == 4]
        d4_wr = [f for f in faces_D4[d] if flint.fmpz_mat([list(D4[i]) for i in sorted(f)]).rank() == 4]
        a4_reps = collapse_by_perms(a4_wr, perms_A4)
        # While any SL_4(Z)-equivalent wall representative yields an isomorphic cellular complex W_4,
        # pinning this canonical D_4 wall representative fixes the downstream Ryshkov Morse chain homotopy
        # tau_3 so that (I - U_{B^4}) on B^4(Gamma, D_{>=1}) is 3-adically well-conditioned across all M.
        prefer_d4 = CANON_D4_WALL if d == 9 else None
        if prefer_d4 is not None:
            assert prefer_d4 in d4_wr, f"Canonical D4 wall rep {prefer_d4} missing from d=9 faces"
        d4_reps = collapse_by_perms(d4_wr, perms_D4, prefer=prefer_d4)
        cands = [('A4', sorted(A4[i] for i in f)) for f in a4_reps] + \
                [('D4', sorted(D4[i] for i in f)) for f in d4_reps]

        sl_reps = []
        for src, rl in cands:
            if not any(find_gl4_equiv_fast(rep['rays'], rl, require_sl=True) is not None for rep in sl_reps):
                bidx, B = cone_basis(rl, d)
                if d == 10 and src == 'A4':
                    auts = auts_A4
                elif d == 10 and src == 'D4':
                    auts = auts_D4
                else:
                    auts = compute_auts_fast(rl)
                # Preserve deterministic generator/BFS order from scout_sl4_voronoi (I_4 first on all 18 orbits).
                sl_auts = [M for M in auts if det4(M[:,0], M[:,1], M[:,2], M[:,3]) == 1]
                assert np.array_equal(sl_auts[0], _I4_INT), f"Expected I_4 first in sl_auts at d={d}"
                ori_signs = [cone_orient_sign(rl, bidx, B, M, rl, bidx, B) for M in sl_auts]
                sl_reps.append({
                    'src': src, 'rays': rl, 'bidx': bidx, 'B': B,
                    'sl_auts': sl_auts, 'ori_signs': ori_signs,
                    'aut_set': {tuple(M.ravel()) for M in sl_auts}
                })
        orbits[d] = sl_reps

    # Now compute EXACT Voronoi boundary maps d_V: d -> d-1 (local facets of each d-cone rep!)
    # AND dualize to exact W_4 coboundary co-faces: for each (d-1)-cone rep rho_i,
    # list ALL d-cones tau = g * tau_j (g in SL_4(Z)) containing rho_i as a facet, with exact sign!
    # Wait: let's compute the local facets of each tau_j first!
    local_facets = {}  # (d, j) -> list of (i, g_mat, sign) where facet F = g_mat * rho_i,
                       # and orientation of F relative to tau_j via g_mat is `sign`!
    for d in range(10, 4, -1):
        for j, tau in enumerate(orbits[d]):
            rl = tau['rays']
            # Enumerate all codim-1 well-rounded facets of tau!
            if d == 10 and tau['src'] == 'D4':
                # D4's 64 facets, pinning canonical D4-D4 and A4-D4 wall representatives first
                ordered_f9 = [CANON_D4_WALL, CANON_A4D4_WALL] + [
                    f for f in faces_D4[9] if f != CANON_D4_WALL and f != CANON_A4D4_WALL
                ]
                facet_ray_lists = [sorted(D4[idx] for idx in f) for f in ordered_f9]
            else:
                # Simplicial cone of d rays: codim-1 facets are the d subsets of size d-1!
                assert len(rl) == d
                facet_ray_lists = [rl[:m] + rl[m+1:] for m in range(d)]

            # Group facets into Stab_SL(tau)-orbits so we only call find_gl4_equiv_fast ONCE per orbit!
            flist = []
            seen_f = {}  # frozenset(frl) -> (i, M, sgn, frozenset(frl))
            for frl in facet_ray_lists:
                fkey = frozenset(frl)
                if fkey in seen_f:
                    continue
                if flint.fmpz_mat([list(v) for v in frl]).rank() < 4:
                    seen_f[fkey] = None
                    continue
                found = None
                for i, rho in enumerate(orbits[d - 1]):
                    M = find_gl4_equiv_fast(rho['rays'], frl, require_sl=True)
                    if M is not None:
                        f_B = np.array([sym_vec(tuple((M @ np.array(rho['rays'][idx], dtype=int)).tolist()))
                                        for idx in rho['bidx']], dtype=int)
                        sgn = facet_outward_sign(rl, tau['bidx'], tau['B'], frl, None, f_B)
                        found = (i, M, sgn)
                        break
                assert found is not None, f"Facet not matched at d={d}, j={j}!"
                i0, M0, sgn0 = found
                # Propagate across tau['sl_auts']!
                # If s in Stab_SL(tau) has orientation s_ori on tau, then s(frl) = (s @ M0)(rho_i0),
                # and its inward orientation in tau is sgn0 * s_ori!
                for s, s_ori in zip(tau['sl_auts'], tau['ori_signs']):
                    img_frl = frozenset(canon_ray((s @ np.array(v, dtype=int)).tolist()) for v in frl)
                    if img_frl not in seen_f:
                        seen_f[img_frl] = (i0, s @ M0, sgn0 * s_ori, img_frl)
            for frl in facet_ray_lists:
                ent = seen_f[frozenset(frl)]
                if ent is not None:
                    flist.append(ent)
            local_facets[(d, j)] = flist

    # Now verify Voronoi d_V^2 = 0 in Z[SL_4(Z)]!
    # d_V(tau_j) = sum_{(i, M, sgn)} sgn * M * rho_i
    # d_V(d_V(tau_j)) = sum_{(i, M1, s1)} sum_{(r, M2, s2)} (s1*s2) * (M1 @ M2) * sigma_r
    # Two terms (r, G) and (r, G') represent the SAME cell iff G^{-1} G' in Stab(sigma_r),
    # with relative sign ori_sign(G^{-1} G')!
    print("Verifying exact Voronoi boundary d_V^2 = 0 in Z[SL_4(Z)]...")
    for d in range(10, 5, -1):
        for j in range(len(orbits[d])):
            # Collect terms grouped by actual ray-set of the (d-2)-face!
            accum = defaultdict(int)
            # Better: canonicalize each (r, G) by the actual cone G * sigma_r and orientation!
            # Wait: let's directly group by (r, frozenset of rays of G*sigma_r), comparing G0^{-1} G in Stab(sigma_r)!
            canon_G = {}
            for i, M1, s1, _ in local_facets[(d, j)]:
                for r, M2, s2, _ in local_facets[(d - 1, i)]:
                    G = M1 @ M2
                    sigma = orbits[d - 2][r]
                    img_rays = frozenset(canon_ray((G @ np.array(v, dtype=int)).tolist()) for v in sigma['rays'])
                    key = (r, img_rays)
                    if key not in canon_G:
                        canon_G[key] = G
                        accum[key] += s1 * s2
                    else:
                        G0 = canon_G[key]
                        # rel = G0^{-1} @ G in Stab(sigma_r)
                        G0_inv = _exact_inv_int(G0)
                        rel = G0_inv @ G
                        assert tuple(rel.ravel()) in sigma['aut_set']
                        rsgn = cone_orient_sign(sigma['rays'], sigma['bidx'], sigma['B'],
                                                rel, sigma['rays'], sigma['bidx'], sigma['B'])
                        accum[key] += s1 * s2 * rsgn
            bad = {k: v for k, v in accum.items() if v != 0}
            assert not bad, f"d_V^2 != 0 at d={d}, j={j}: {len(bad)} nonzero terms!"
        print(f"  d={d:2d} -> {d-2:2d}: d_V^2 = 0 EXACTLY across all {len(orbits[d])} orbits!")

    # Now build the EXACT DUAL co-face incidence for W_4!
    # For each (d-1)-rep rho_i, find ALL d-cones tau = G * tau_j containing rho_i as a facet!
    # How: for each j, group local_facets[(d, j)] with target == i into S_{tau_j}-orbits!
    # For each S_{tau_j}-orbit rep (i, M, sgn, frl): M * rho_i = frl subset tau_j, so M^{-1} * tau_j contains rho_i!
    # Letting s run over S_{rho_i}, tau = s @ M^{-1} * tau_j gives all cones in this orbit;
    # deduplicate by the actual ray-set of tau = (s @ M^{-1}) * tau_j!
    cofaces = {}  # (d-1, i) -> list of (j, G, sgn) where G * tau_j has rho_i as a facet with sign sgn!
    for d in range(10, 4, -1):
        for i, rho in enumerate(orbits[d - 1]):
            found_cones = {}  # (j, frozenset(rays)) -> (j, G, sgn)
            for j, tau in enumerate(orbits[d]):
                for ti, M, sgn, _ in local_facets[(d, j)]:
                    if ti != i:
                        continue
                    M_inv = _exact_inv_int(M)
                    for s, s_ori in zip(rho['sl_auts'], rho['ori_signs']):
                        G = s @ M_inv
                        # G * tau_j has G * (M * rho_i) = s * rho_i = rho_i (with orientation s_ori!)
                        # Wait: check exact sign of rho_i inside G * tau_j:
                        # M(rho_i) inside tau_j has sign sgn.
                        # Applying G = s M^{-1} sends (tau_j, M(rho_i)) -> (G tau_j, s(rho_i)).
                        # Since G in SL_4(Z), orientation of s(rho_i) in G(tau_j) equals sgn,
                        # and s(rho_i) = s_ori * rho_i, so rho_i in G(tau_j) has sign sgn * s_ori!
                        tau_rays = frozenset(canon_ray((G @ np.array(v, dtype=int)).tolist()) for v in tau['rays'])
                        key = (j, tau_rays)
                        if key not in found_cones:
                            found_cones[key] = (j, G, sgn * s_ori)
                        else:
                            # Cross-check sign consistency!
                            _, G0, sgn0 = found_cones[key]
                            G0_inv = _exact_inv_int(G0)
                            rel = G0_inv @ G
                            assert tuple(rel.ravel()) in tau['aut_set']
                            rsgn = cone_orient_sign(tau['rays'], tau['bidx'], tau['B'],
                                                    rel, tau['rays'], tau['bidx'], tau['B'])
                            assert sgn0 == (sgn * s_ori) * rsgn, "Coface sign mismatch!"
            # Preserve deterministic insertion order from deterministic orbits/local_facets/sl_auts traversal
            cofaces[(d - 1, i)] = list(found_cones.values())
        counts = [len(cofaces[(d - 1, i)]) for i in range(len(orbits[d - 1]))]
        print(f"  Co-faces d-1={d-1:2d} -> d={d:2d} (W_4 delta^{10-d} -> {11-d}): counts per orbit = {counts}")

    print(f"Built full exact W_4 complex in {time.time()-t0:.2f}s!\n")
    return orbits, cofaces


def compute_cohomology_gamma0(orbits, cofaces, N, chi_func, mod_p=1000003, zeta_mod_p=None):
    """Compute exact H^k(Gamma_0'(N), chi) mod mod_p (a large prime, giving exact char-0 ranks!).
    Gamma_0'(N) = {g in SL_4(Z) : g[0,1] = g[0,2] = g[0,3] = 0 mod N}.
    Right cosets Gamma_0'(N) \ SL_4(Z) are parametrized by P^3(F_N) via row 0 of h (for N=1, 1 coset!).
    Wait: right action of g in SL_4(Z) on row vector v in P^3(F_N) is v -> v @ g mod N!
    Wait: our cochains live on LEFT SL_4(Z)-cells sigma = g * sigma_j!
    A Gamma-equivariant cochain Phi satisfies Phi(gamma * sigma) = chi(gamma) * Phi(sigma)
    (where chi(gamma) = chi_func(gamma[0,0] mod N)).
    Equivalently, by Shapiro's lemma, C^k(W_4; chi) = Hom_{SL_4(Z)}(C_k(W_4), Coind_Gamma^{SL_4} chi)!
    A coset of Gamma \ SL_4(Z) is a projective ROW vector r in P^3(F_N)!
    Wait: let's be 100% explicit about LEFT cosets h * Gamma vs RIGHT cosets Gamma * h!
    If sigma = g * sigma_j, write g = gamma * h where gamma in Gamma_0'(N) and h is a chosen
    right-coset representative of Gamma \ SL_4(Z):
      row_0(g) = row_0(gamma * h) = gamma[0,0] * row_0(h) mod N!
    YES!! Let r = canon_P3(row_0(g) mod N) in P^3(F_N), with canonical representative vector u(r) in F_N^4
    (first nonzero entry = 1)!
    Then row_0(g) = lambda(g) * u(r) mod N, where lambda(g) = first nonzero entry of row_0(g) mod N!
    Check multiplicativity under left multiplication by gamma in Gamma_0'(N):
      row_0(gamma * g) = gamma[0,0] * row_0(g) = (gamma[0,0] * lambda(g)) * u(r) mod N!
    SO:
      r(gamma * g) = r(g)  (EXACT RIGHT-COSET LABEL!)
      lambda(gamma * g) = gamma[0,0] * lambda(g) mod N!
    Therefore, if we define for EVERY g in SL_4(Z) and orbit j:
      tilde_Phi(r(g), j) := chi(lambda(g))^{-1} * Phi(g * sigma_j)
    Check well-definedness under g -> gamma * g (gamma in Gamma):
      chi(lambda(gamma g))^{-1} * Phi(gamma g sigma_j)
      = chi(gamma_{00})^{-1} chi(lambda(g))^{-1} * chi(gamma_{00}) Phi(g sigma_j)
      = tilde_Phi(r(g), j)!!
    AND check invariance under right multiplication by s in Stab_{SL_4}(sigma_j):
      g * s * sigma_j = ori(s) * (g * sigma_j), so:
      Phi(g * s * sigma_j) = ori(s) * Phi(g * sigma_j)
      => chi(lambda(g s)) * tilde_Phi(r(g s), j) = ori(s) * chi(lambda(g)) * tilde_Phi(r(g), j)!
    Look how insanely clean that is! We don't even need coset matrix representatives h —
    EVERYTHING depends ONLY on the row vector u in P^3(F_N) and the scalar lambda(u @ s)!!
      For u in P^3(F_N) (normalized: first nonzero entry = 1):
        u @ s = c * u' (mod N)  with u' normalized, c in (Z/NZ)^x!
      Then the stabilizer relation is simply:
        tilde_Phi(u', j) = ori(s) * chi(c)^{-1} * tilde_Phi(u, j)!!
    And the coboundary delta^k on (u, i) (where (u, i) represents a (d-1)-cone at row u):
      (delta^k tilde_Phi)(u, i) = sum_{(j, G, sgn) in cofaces[(d-1, i)]} sgn * chi(c_{u, G}) * tilde_Phi(u', j)
      where u @ G = c_{u, G} * u' (mod N)!!
    WAIT A SECOND! DOUBLE-CHECK THAT SIGN & ORDER OF u @ G!
    Let g have row_0(g) = u (so lambda(g) = 1).
    Then Phi(g * rho_i) = tilde_Phi(u, i).
    And delta^k Phi(g * rho_i) = sum_{(j, G, sgn)} sgn * Phi(g * G * tau_j)
      = sum sgn * chi(lambda(g G)) * tilde_Phi(r(g G), j)!
    Since row_0(g G) = row_0(g) @ G = u @ G = c * u' (mod N), we have:
      r(g G) = u',  lambda(g G) = c!
    SO:
      (delta^k tilde_Phi)(u, i) = sum_{(j, G, sgn)} sgn * chi(c) * tilde_Phi(u', j)!!
    100% RIGOROUS, ZERO COSET MATRICES NEEDED!!
    """
    # Enumerate P^3(Z/NZ) (if N=1, single dummy point; if N prime or prime power, primitive vectors mod N!)
    if N == 1:
        pts = [(1, 0, 0, 0)]
        def norm_vec(v):
            return (1, 0, 0, 0), 1
    else:
        # Works for any prime or prime power N (e.g., N=8)!
        # Wait: primitive vectors in (Z/NZ)^4 modulo (Z/NZ)^x!
        import math
        units = [a for a in range(1, N) if math.gcd(a, N) == 1]
        unit_inv = {a: pow(a, -1, N) for a in units}
        seen_p = set()
        pts = []
        canon_map = {}
        for v in itertools.product(range(N), repeat=4):
            if math.gcd(math.gcd(v[0], v[1]), math.gcd(v[2], v[3]), N) != 1:
                continue
            if v in canon_map:
                continue
            # v is canonical rep for its (Z/NZ)^x-orbit
            pts.append(v)
            for c in units:
                cv = tuple((c * x) % N for x in v)
                canon_map[cv] = (v, c)
        def norm_vec(v):
            vm = tuple(x % N for x in v)
            return canon_map[vm]

    pt_idx = {u: idx for idx, u in enumerate(pts)}
    n_pts = len(pts)

    # Precompute chi values mod mod_p on units (Z/NZ)^x
    chi_val = {c: chi_func(c) % mod_p for c in range(1, N) if math.gcd(c, N) == 1} if N > 1 else {1: 1}
    chi_inv = {c: pow(v, mod_p - 2, mod_p) for c, v in chi_val.items() if v != 0}

    # For each W_4 cell dim k = 0..6 (cone dim d = 10 - k), find the surviving orbits
    # under Stab_{SL_4}(sigma_j) acting on P^3(Z/NZ) with twisted sign ori(s)*chi(c)^{-1}!
    # For each (u_idx, j), determine whether it survives (no self-contradiction in stabilizer)
    # and its (basis_idx, scalar_mult) relative to its orbit rep!
    basis_map = {}  # k -> (n_basis, dict (u_idx, j) -> (b_idx, mult_mod_p) or None if killed)
    for k in range(7):
        d = 10 - k
        reps = orbits[d]
        bmap = {}
        n_basis = 0
        for j, cell in enumerate(reps):
            visited = {}  # u_idx -> (b_idx, mult) or None
            for u_idx, u in enumerate(pts):
                if u_idx in visited:
                    continue
                # BFS orbit of u under sl_auts of cell j!
                # Relation: tilde(u') = ori(s) * chi(c)^{-1} * tilde(u)
                # Wait: check sign convention!
                # g s sigma_j = ori(s) g sigma_j
                # chi(c) tilde(u') = ori(s) tilde(u) => tilde(u') = ori(s) * chi(c)^{-1} * tilde(u)!
                orb = {u_idx: 1}
                queue = [u_idx]
                killed = False
                while queue:
                    cur_idx = queue.pop()
                    cur_u = pts[cur_idx]
                    cur_m = orb[cur_idx]
                    for s, s_ori in zip(cell['sl_auts'], cell['ori_signs']):
                        # u' = cur_u @ s
                        v = (cur_u[0]*int(s[0,0]) + cur_u[1]*int(s[1,0]) + cur_u[2]*int(s[2,0]) + cur_u[3]*int(s[3,0]),
                             cur_u[0]*int(s[0,1]) + cur_u[1]*int(s[1,1]) + cur_u[2]*int(s[2,1]) + cur_u[3]*int(s[3,1]),
                             cur_u[0]*int(s[0,2]) + cur_u[1]*int(s[1,2]) + cur_u[2]*int(s[2,2]) + cur_u[3]*int(s[3,2]),
                             cur_u[0]*int(s[0,3]) + cur_u[1]*int(s[1,3]) + cur_u[2]*int(s[2,3]) + cur_u[3]*int(s[3,3]))
                        nxt_u, c = norm_vec(v)
                        nxt_idx = pt_idx[nxt_u]
                        fac = ((s_ori % mod_p) * chi_inv[c]) % mod_p
                        nxt_m = (cur_m * fac) % mod_p
                        if nxt_idx not in orb:
                            orb[nxt_idx] = nxt_m
                            queue.append(nxt_idx)
                        elif orb[nxt_idx] != nxt_m:
                            killed = True
                if killed:
                    for idx in orb:
                        visited[idx] = None
                else:
                    bid = n_basis
                    n_basis += 1
                    for idx, m in orb.items():
                        visited[idx] = (bid, m)
            for u_idx, val in visited.items():
                if val is not None:
                    bmap[(u_idx, j)] = val
        basis_map[k] = (n_basis, bmap)

    dims = [basis_map[k][0] for k in range(7)]

    # Build coboundary matrices delta^k : C^k -> C^{k+1} (for k = 0..5) mod mod_p
    # Row = basis element b_row of C^{k+1}, Col = basis element b_col of C^k.
    mats = []
    for k in range(6):
        d = 10 - k  # source is d-cones, target is (d-1)-cones!
        n_src, src_map = basis_map[k]
        n_tgt, tgt_map = basis_map[k + 1]
        # Pick one canonical (u_idx, i) with mult == 1 for each target basis element!
        tgt_reps = {}
        for (u_idx, i), (bid, m) in tgt_map.items():
            if bid not in tgt_reps and m == 1:
                tgt_reps[bid] = (u_idx, i)
        assert len(tgt_reps) == n_tgt

        rows_data = defaultdict(int)
        for bid, (u_idx, i) in tgt_reps.items():
            u = pts[u_idx]
            for j, G, sgn in cofaces[(d - 1, i)]:
                v = (u[0]*int(G[0,0]) + u[1]*int(G[1,0]) + u[2]*int(G[2,0]) + u[3]*int(G[3,0]),
                     u[0]*int(G[0,1]) + u[1]*int(G[1,1]) + u[2]*int(G[2,1]) + u[3]*int(G[3,1]),
                     u[0]*int(G[0,2]) + u[1]*int(G[1,2]) + u[2]*int(G[2,2]) + u[3]*int(G[3,2]),
                     u[0]*int(G[0,3]) + u[1]*int(G[1,3]) + u[2]*int(G[2,3]) + u[3]*int(G[3,3]))
                u2, c = norm_vec(v)
                u2_idx = pt_idx[u2]
                src_entry = src_map.get((u2_idx, j))
                if src_entry is None:
                    continue
                col, cm = src_entry
                val = ((sgn % mod_p) * chi_val[c] * cm) % mod_p
                rows_data[(bid, col)] = (rows_data[(bid, col)] + val) % mod_p

        M = flint.nmod_mat(n_tgt, n_src, mod_p)
        for (r, c), v in rows_data.items():
            if v:
                M[r, c] = v
        mats.append(M)

    # Verify delta^{k+1} @ delta^k == 0 EXACTLY!
    for k in range(5):
        prod = mats[k + 1] * mats[k]
        assert prod.rank() == 0, f"delta^{k+1} o delta^{k} != 0! rank={prod.rank()}"

    ranks = [M.rank() for M in mats]
    betti = []
    for k in range(7):
        ker_dim = dims[k] - (ranks[k] if k < 6 else 0)
        im_dim = ranks[k - 1] if k > 0 else 0
        betti.append(ker_dim - im_dim)
    return n_pts, dims, ranks, betti


def main():
    cache_path = os.path.join(os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache")), "w4_complex.pkl")
    if os.path.exists(cache_path):
        with open(cache_path, "rb") as f:
            orbits, cofaces = pickle.load(f)
        print("Loaded cached W_4 complex!", flush=True)
    else:
        orbits, cofaces = build_W4_complex()
        os.makedirs(os.path.dirname(cache_path), exist_ok=True)
        tmp_p = cache_path + ".tmp"
        with open(tmp_p, "wb") as f:
            pickle.dump((orbits, cofaces), f)
        os.replace(tmp_p, cache_path)
        print(f"Cached W_4 complex to {cache_path}", flush=True)
    mod_p = 1000003  # 1000003 == 1 mod 3! So cube roots of unity exist mod 1000003!
    # Find primitive cube root of unity mod 1000003
    w3 = pow(2, (mod_p - 1) // 3, mod_p)
    assert (w3 * w3 + w3 + 1) % mod_p == 0 and w3 != 1

    tests = [
        ("SL_4(Z) triv", 1, lambda c: 1),
        ("Gamma_0'(3) triv", 3, lambda c: 1),
        ("Gamma_0'(3) chi_-3 (ODD)", 3, lambda c: 1 if c % 3 == 1 else -1),
        ("Gamma_0'(5) triv", 5, lambda c: 1),
        ("Gamma_0'(5) chi_5 (EVEN quad)", 5, lambda c: 1 if c % 5 in (1, 4) else -1),
        ("Gamma_0'(7) triv", 7, lambda c: 1),
        ("Gamma_0'(7) chi_7^(3) (EVEN cubic!)", 7, lambda c: {1: 1, 6: 1, 2: w3, 5: w3, 4: (w3*w3)%mod_p, 3: (w3*w3)%mod_p}[c % 7]),
        ("Gamma_0'(8) chi_8 (EVEN quad)", 8, lambda c: 1 if c % 8 in (1, 7) else -1),
        ("Gamma_0'(9) chi_9^(3) (EVEN cubic)", 9, lambda c: {1: 1, 8: 1, 2: w3, 7: w3, 4: (w3*w3)%mod_p, 5: (w3*w3)%mod_p}[c % 9]),
    ]
    print(f"{'Case':<36} | {'idx':>4} | {'C^0..C^6':<30} | {'H^0..H^6'}", flush=True)
    print("-" * 105, flush=True)
    for name, N, chi in tests:
        t1 = time.time()
        n_pts, dims, ranks, betti = compute_cohomology_gamma0(orbits, cofaces, N, chi, mod_p=mod_p)
        print(f"{name:<36} | {n_pts:4d} | {str(dims):<30} | {betti}  ({time.time()-t1:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
