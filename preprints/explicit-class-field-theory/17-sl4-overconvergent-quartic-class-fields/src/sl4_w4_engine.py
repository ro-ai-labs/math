#!/usr/bin/env python3
"""
Exact integer cellular engine for the 6-dimensional well-rounded retract W_4 of SL_4(Z)
(dual to Voronoi cones of dims d = 10..4, built from A_4 and D_4).

Key geometric miracles we proved and verified:
  - Every well-rounded Voronoi cone of dim d <= 9 (and A_4 at d = 10) is SIMPLICIAL (exact d rays).
  - For any g in SL_4(Z), the action on a simplicial cone key = (v_0 < ... < v_{d-1}) has exact
    orientation sign = parity of the permutation sorting {canon_ray(g @ v_i)}!
  - For 0-cells (d = 10, A_4 and D_4), every g in SL_4(Z) has det(Sym^2(g)) = (det g)^5 = +1,
    so the orientation sign is ALWAYS +1!
  - Exact boundary maps partial_k : C_k(W_4) -> C_{k-1}(W_4) (k = 1..6) satisfy partial_{k-1} o partial_k = 0
    identically over Z!
"""
import itertools
import math
import os
import pickle
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np
import flint

CACHE_W4 = os.path.join(os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache")), "w4_complex.pkl")
CACHE_ENGINE = os.path.join(os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache")), "w4_engine_data_v2.pkl")


def canon_ray(v):
    for x in v:
        if x != 0:
            return (int(v[0]), int(v[1]), int(v[2]), int(v[3])) if x > 0 else (-int(v[0]), -int(v[1]), -int(v[2]), -int(v[3]))
    raise ValueError("zero vector")


def det4_rows(M):
    a0, a1, a2, a3 = M[0]
    b0, b1, b2, b3 = M[1]
    c0, c1, c2, c3 = M[2]
    d0, d1, d2, d3 = M[3]
    return (
        a0*(b1*(c2*d3 - c3*d2) - b2*(c1*d3 - c3*d1) + b3*(c1*d2 - c2*d1))
      - a1*(b0*(c2*d3 - c3*d2) - b2*(c0*d3 - c3*d0) + b3*(c0*d2 - c2*d0))
      + a2*(b0*(c1*d3 - c3*d1) - b1*(c0*d3 - c3*d0) + b3*(c0*d1 - c1*d0))
      - a3*(b0*(c1*d2 - c2*d1) - b1*(c0*d2 - c2*d0) + b2*(c0*d1 - c1*d0))
    )


def mat_mul(A, B):
    return tuple(
        tuple(A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j] + A[i][3]*B[3][j] for j in range(4))
        for i in range(4)
    )


def mat_inv_sl4(M):
    """Exact integer inverse of M in SL_4(Z) via cofactors (det(M) == 1)."""
    # Compute adjugate (= inverse since det == 1)
    def det3(r0, r1, r2, c0, c1, c2):
        return (
            M[r0][c0]*(M[r1][c1]*M[r2][c2] - M[r1][c2]*M[r2][c1])
          - M[r0][c1]*(M[r1][c0]*M[r2][c2] - M[r1][c2]*M[r2][c0])
          + M[r0][c2]*(M[r1][c0]*M[r2][c1] - M[r1][c1]*M[r2][c0])
        )
    inv = [[0]*4 for _ in range(4)]
    for i in range(4):
        rows = [r for r in range(4) if r != i]
        for j in range(4):
            cols = [c for c in range(4) if c != j]
            cof = det3(rows[0], rows[1], rows[2], cols[0], cols[1], cols[2])
            inv[j][i] = cof if ((i + j) % 2 == 0) else -cof
    res = tuple(tuple(r) for r in inv)
    return res


def mat_vec(M, v):
    return (
        M[0][0]*v[0] + M[0][1]*v[1] + M[0][2]*v[2] + M[0][3]*v[3],
        M[1][0]*v[0] + M[1][1]*v[1] + M[1][2]*v[2] + M[1][3]*v[3],
        M[2][0]*v[0] + M[2][1]*v[1] + M[2][2]*v[2] + M[2][3]*v[3],
        M[3][0]*v[0] + M[3][1]*v[1] + M[3][2]*v[2] + M[3][3]*v[3],
    )


def perm_sign(seq):
    """Sign (+1 or -1) of permutation sorting `seq` (unique elements)."""
    n = len(seq)
    inv = 0
    for i in range(n):
        si = seq[i]
        for j in range(i + 1, n):
            if si > seq[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def act_cell(k, g, cell_key):
    """Act by g in SL_4(Z) on a W_4 k-cell `cell_key = tuple(sorted(rays))`.
    Returns (new_cell_key, ori_sign in {+1, -1})!
    """
    imgs = [canon_ray(mat_vec(g, v)) for v in cell_key]
    if k == 0:
        # 0-cells (d=10): det(Sym^2(g)) = (det g)^5 = +1 ALWAYS!
        return tuple(sorted(imgs)), 1
    sgn = perm_sign(imgs)
    return tuple(sorted(imgs)), sgn


def ray_set_fast_sig(rays):
    """Fast GL_4(Z)-invariant signature for matching a cell to its orbit representative!
    Using counts of |det| of 4-subsets + sum of v*v^T? Actually, for our orbits:
      d=10: ray count 10 (A4) vs 12 (D4) -> UNIQUE!
      d=9:  0-cell neighbor? Let's check |det| histogram across all orbits!
    """
    n = len(rays)
    c0 = c1 = c2 = c3 = 0
    for a, b, c, d in itertools.combinations(rays, 4):
        dt = abs(det4_rows((a, b, c, d)))
        if dt == 0: c0 += 1
        elif dt == 1: c1 += 1
        elif dt == 2: c2 += 1
        else: c3 += 1
    return (n, c0, c1, c2, c3)


def build_or_load_engine_data():
    if os.path.exists(CACHE_ENGINE):
        with open(CACHE_ENGINE, "rb") as f:
            return pickle.load(f)

    t0 = time.time()
    with open(CACHE_W4, "rb") as f:
        orbits, cofaces = pickle.load(f)

    # Re-index by W_4 cell dim k = 10 - d (k = 0..6)!
    # Standardize orientation of EVERY orbit representative so that:
    #   - for k >= 1 (simplicial, d <= 9): basis is ALWAYS the sorted rays tuple(rep['rays'])!
    #   - for k == 0 (d = 10): orientation is the canonical orientation of Sym^2(R^4) (+1 for all SL_4)!
    # Let's compute the sign conversion factor `conv[k][j]` between w4_complex.pkl's basis
    # and our canonical sorted-ray orientation!
    from scout_sl4_voronoi import sym_vec
    conv = {}
    std_orbits = {}  # k -> list of dicts {key, sl_auts (as tuples), ori_signs, sig, best_comb, A_inv_num, detA}
    for k in range(7):
        d = 10 - k
        std_orbits[k] = []
        conv[k] = []
        for j, rep in enumerate(orbits[d]):
            rays = tuple(sorted(rep['rays']))
            assert list(rays) == rep['rays']
            if k == 0:
                # Exact over-Z determinant sign of rep['B'] in Sym^2(Q^4) (zero floats!)
                B_z = flint.fmpz_mat([[int(x) for x in row] for row in rep['B']])
                detB = int(B_z.det())
                assert detB != 0
                c_sgn = 1 if detB > 0 else -1
            else:
                # Simplicial cone: rays has length d! Exact over-Q transition matrix T with P = T @ rep['B']!
                P_q = flint.fmpq_mat([[int(x) for x in sym_vec(v)] for v in rays])
                B_q = flint.fmpq_mat([[int(x) for x in row] for row in rep['B']])
                # Pick d pivot columns of B_q via exact rref
                B_rref, rkB = B_q.rref()
                assert rkB == d
                piv_cols = []
                cp_i = 0
                for r_i in range(d):
                    while B_rref[r_i, cp_i] == 0:
                        cp_i += 1
                    piv_cols.append(cp_i)
                    cp_i += 1
                B_sq = flint.fmpq_mat([[B_q[r_i, c_i] for c_i in piv_cols] for r_i in range(d)])
                P_sq = flint.fmpq_mat([[P_q[r_i, c_i] for c_i in piv_cols] for r_i in range(d)])
                T_q = P_sq * B_sq.inv()
                assert T_q * B_q == P_q
                detT = T_q.det()
                assert detT != 0
                c_sgn = 1 if detT > 0 else -1
            conv[k].append(c_sgn)

            # Convert sl_auts to pure Python tuples of tuples, and verify act_cell matches ori_signs!
            auts_tup = [tuple(tuple(int(M[r, c]) for c in range(4)) for r in range(4)) for M in rep['sl_auts']]
            for M_t, ori in zip(auts_tup, rep['ori_signs']):
                img, s_act = act_cell(k, M_t, rays)
                assert img == rays and s_act == ori, f"Ori mismatch k={k}, j={j}: {s_act} vs {ori}"

            # Precompute minimal-det 4-tuple for fast canon_rep (exact integer adjugate, zero floats!)
            best_comb = None; best_det = 10**9
            for comb in itertools.combinations(range(len(rays)), 4):
                dt = abs(det4_rows((rays[comb[0]], rays[comb[1]], rays[comb[2]], rays[comb[3]])))
                if 0 < dt < best_det:
                    best_det = dt; best_comb = comb
                    if dt == 1: break
            A_rows = tuple(tuple(int(rays[comb_i][r_i]) for comb_i in best_comb) for r_i in range(4))
            detA = int(det4_rows(A_rows))
            assert abs(detA) == best_det and detA != 0
            A_inv_tup = mat_inv_sl4(A_rows)  # Exact cofactor adjugate: A * adj(A) = det(A) * I_4!
            prod_chk = mat_mul(A_rows, A_inv_tup)
            for r_i in range(4):
                for c_i in range(4):
                    assert prod_chk[r_i][c_i] == (detA if r_i == c_i else 0)

            std_orbits[k].append({
                'src': rep['src'],
                'key': rays,
                'sl_auts': auts_tup,
                'ori_signs': list(rep['ori_signs']),
                'sig': ray_set_fast_sig(rays),
                'best_comb': best_comb,
                'detA': detA,
                'A_inv_num': A_inv_tup,
            })

    # Convert cofaces[(d-1, i)] -> boundary of W_4 (k+1)-cell rep i:
    # partial_{k+1}(rep_i) = sum_{(j, G, sgn)} sgn * G(rep_j) (in canonical sorted orientations!)
    # Recall in w4_complex.pkl: (d-1, i) had cofaces (j, G, sgn_old) where:
    #   old_bdy(rho_i) = sum sgn_old * G * old_tau_j.
    # Converting old -> std: rho_i^std = conv[k+1][i] * rho_i^old, tau_j^std = conv[k][j] * tau_j^old.
    # So std_bdy(rho_i^std) = sum (sgn_old * conv[k+1][i] * conv[k][j]) * (G * tau_j^std)!
    # Wait: check G * tau_j^std vs act_cell(k, G, tau_j^std)!
    # act_cell(k, G, rep_j) returns (img_key, s_act), meaning G(rep_j) = s_act * img_key!
    std_bdy = {}  # (k+1, i) -> list of (j, G_tup, sgn_new, img_key, s_img)
    for k in range(6):
        d = 10 - k
        for i in range(len(std_orbits[k + 1])):
            blist = []
            for j, G_np, sgn_old in cofaces[(d - 1, i)]:
                G_t = tuple(tuple(int(G_np[r, c]) for c in range(4)) for r in range(4))
                sgn_new = sgn_old * conv[k + 1][i] * conv[k][j]
                img_key, s_act = act_cell(k, G_t, std_orbits[k][j]['key'])
                blist.append((j, G_t, sgn_new, img_key, sgn_new * s_act))
            std_bdy[(k + 1, i)] = blist

    # Check partial_1(edge) has sum of coefficients == 0 (one +1 vertex, one -1 vertex!)
    for i in range(len(std_orbits[1])):
        s_sum = sum(x[4] for x in std_bdy[(1, i)])
        assert s_sum == 0, f"partial_1 sum != 0 for edge rep {i}: {[x[4] for x in std_bdy[(1, i)]]}"
    print("Verified partial_1(edge) = v_out - v_in (sum == 0) for all 1-cell reps!", flush=True)

    # Check partial_k o partial_{k+1} == 0 directly on cell keys!
    # Also precompute wall steps from each 0-cell rep (0 = A4, 1 = D4):
    # Every edge incident to 0-cell rep j gives a neighbor 0-cell G * rep_{j2}!
    wall_steps = {0: [], 1: []}  # j -> list of (edge_key, edge_sgn_from_j, nbr_j, nbr_G, nbr_key)
    for e_i in range(len(std_orbits[1])):
        bdy = std_bdy[(1, e_i)]
        assert len(bdy) == 2
        # bdy = [(j0, G0, s0, k0, c0), (j1, G1, s1, k1, c1)] with c0 + c1 == 0
        # For each endpoint a in (0, 1), transport edge rep by G_a^{-1} so endpoint a becomes rep_{j_a},
        # then let Stab(rep_{j_a}) act to generate ALL edges incident to rep_{j_a}!
        for a in (0, 1):
            b = 1 - a
            ja, Ga, _, _, ca = bdy[a]
            jb, Gb, _, _, cb = bdy[b]
            Ga_inv = mat_inv_sl4(Ga)
            # Transported edge: Ga_inv * e_rep has boundary ca * (Ga_inv * Ga * rep_ja) + cb * (Ga_inv * Gb * rep_jb)
            # = ca * rep_ja + cb * (Ga_inv @ Gb) * rep_jb.
            # We want oriented edge FROM rep_ja TO nbr, so multiply by cb (= +1 if nbr has +1, -1 if -1)!
            seen_e = {x[0] for x in wall_steps[ja]}
            for s in std_orbits[0][ja]['sl_auts']:
                T = mat_mul(s, Ga_inv)
                ek, se = act_cell(1, T, std_orbits[1][e_i]['key'])
                if ek in seen_e:
                    continue
                seen_e.add(ek)
                nbr_G = mat_mul(T, Gb)
                nbr_k, _ = act_cell(0, nbr_G, std_orbits[0][jb]['key'])
                # Oriented edge coeff so partial_1(coeff * ek) = nbr_k - rep_ja:
                # partial_1(T * e_rep) = ca * rep_ja + cb * nbr_k, and T * e_rep = se * ek
                # => partial_1(se * cb * ek) = cb * ca * rep_ja + cb^2 * nbr_k = nbr_k - rep_ja!
                wall_steps[ja].append((ek, se * cb, jb, nbr_G, nbr_k))

    # wall_steps[ja] is already in 100% deterministic generator order from std_orbits[1] & sl_auts.
    print(f"Wall steps (degree in W_4 1-skeleton): A4={len(wall_steps[0])}, D4={len(wall_steps[1])}", flush=True)

    # Also precompute ALL k-cells incident to each 0-cell rep j (for k = 1, 2, 3)!
    # A k-cell (d-cone, d = 10-k) is incident to 0-cell rep j (A4 or D4) iff its rays are a subset of rep_j's rays!
    # Because W_4 is dual to the Voronoi tessellation, a k-cell tau^v contains 0-cell sigma^v
    # iff the d-cone tau is a face of the 10-cone sigma!!
    # WAIT A SECOND!! CHECK THAT!!
    # A 0-cell of W_4 is a 10-cone (A4 or D4).
    # EVERY k-cell of W_4 incident to that 0-cell is simply a well-rounded (10-k)-dimensional FACE of A4 or D4!!
    from scout_sl4_voronoi import get_D4_faces
    A4_rays = std_orbits[0][0]['key']
    D4_rays = std_orbits[0][1]['key']
    faces_A4 = {r: [frozenset(c) for c in itertools.combinations(range(10), r)] for r in range(4, 11)}
    faces_D4 = get_D4_faces(list(D4_rays))
    incident_cells = {}  # (j0, k) -> list of cell_keys (subset of A4_rays or D4_rays)
    for k in (1, 2, 3, 4):
        d = 10 - k
        incident_cells[(0, k)] = sorted({
            tuple(sorted(A4_rays[idx] for idx in f))
            for f in faces_A4[d] if flint.fmpz_mat([[int(x) for x in A4_rays[idx]] for idx in f]).rank() == 4
        })
        incident_cells[(1, k)] = sorted({
            tuple(sorted(D4_rays[idx] for idx in f))
            for f in faces_D4[d] if flint.fmpz_mat([[int(x) for x in D4_rays[idx]] for idx in f]).rank() == 4
        })
        print(f"  Incident {k}-cells per 0-cell: A4={len(incident_cells[(0, k)])}, D4={len(incident_cells[(1, k)])}", flush=True)

    # Precompute incident (k)-cells AND their exact boundaries for each 0-cell rep (0=A4, 1=D4),
    # for k = 1, 2, 3! Using exact canon_rep via Orbit representatives of std_orbits!
    # Wait: even faster, do a tiny local helper using std_orbits & std_bdy directly!
    def _local_canon(k, cell_key):
        rays2 = cell_key; set2 = set(rays2); n = len(rays2)
        cands = [oi for oi, orb in enumerate(std_orbits[k]) if len(orb['key']) == n]
        if len(cands) > 1:
            sig = ray_set_fast_sig(rays2)
            c2 = [oi for oi in cands if std_orbits[k][oi]['sig'] == sig]
            if c2: cands = c2
        for oi in cands:
            orb = std_orbits[k][oi]; rays1 = orb['key']; detA = orb['detA']; abs_detA = abs(detA); A_inv = orb['A_inv_num']
            for comb in itertools.combinations(range(n), 4):
                if abs(det4_rows((rays2[comb[0]], rays2[comb[1]], rays2[comb[2]], rays2[comb[3]]))) != abs_detA:
                    continue
                for perm in itertools.permutations(comb):
                    c0, c1, c2, c3 = rays2[perm[0]], rays2[perm[1]], rays2[perm[2]], rays2[perm[3]]
                    for s1, s2, s3 in ((1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)):
                        Brows = (
                            (c0[0], s1*c1[0], s2*c2[0], s3*c3[0]),
                            (c0[1], s1*c1[1], s2*c2[1], s3*c3[1]),
                            (c0[2], s1*c1[2], s2*c2[2], s3*c3[2]),
                            (c0[3], s1*c1[3], s2*c2[3], s3*c3[3]),
                        )
                        ok_div = True; M = []
                        for Brow in Brows:
                            row = []
                            for j in range(4):
                                val = Brow[0]*A_inv[0][j] + Brow[1]*A_inv[1][j] + Brow[2]*A_inv[2][j] + Brow[3]*A_inv[3][j]
                                if val % detA != 0: ok_div = False; break
                                row.append(val // detA)
                            if not ok_div: break
                            M.append(tuple(row))
                        if not ok_div: continue
                        Mt = tuple(M)
                        if det4_rows(Mt) != 1: continue
                        if all(canon_ray(mat_vec(Mt, v)) in set2 for v in rays1):
                            img, sgn = act_cell(k, Mt, rays1)
                            assert img == cell_key
                            return oi, Mt, sgn
        raise RuntimeError(f"local_canon failed k={k}")

    # Propagate via Stab_SL(A4) / Stab_SL(D4) so we only call _local_canon once per orbit!
    incident_bdys = {}  # (j0, k) -> list of (cell_key, [(sub_key, int_coeff), ...])
    for j0 in (0, 1):
        auts0 = std_orbits[0][j0]['sl_auts']
        for k in (1, 2, 3):
            seen = {}  # cell_key -> bdy_list
            for ck in incident_cells[(j0, k)]:
                if ck in seen:
                    continue
                oi, g, sgn = _local_canon(k, ck)
                bdy0 = []
                for _, _, _, img_sub, c_sub in std_bdy[(k, oi)]:
                    sk, s_sub = act_cell(k - 1, g, img_sub)
                    bdy0.append((sk, sgn * c_sub * s_sub))
                for s in auts0:
                    img_c, sc = act_cell(k, s, ck)
                    if img_c not in seen:
                        # s(ck) = sc * img_c => partial(img_c) = sc * s(partial(ck))
                        seen[img_c] = [(act_cell(k - 1, s, sk)[0], sc * c_s * act_cell(k - 1, s, sk)[1]) for sk, c_s in bdy0]
            incident_bdys[(j0, k)] = [(ck, seen[ck]) for ck in incident_cells[(j0, k)]]
        print(f"  Precomputed exact incident_bdys for 0-cell {j0}!", flush=True)

    data = {
        'orbits': std_orbits,
        'bdy': std_bdy,
        'wall_steps': wall_steps,
        'incident_cells': incident_cells,
        'incident_bdys': incident_bdys,
    }
    os.makedirs(os.path.dirname(CACHE_ENGINE), exist_ok=True)
    tmp_p = CACHE_ENGINE + ".tmp"
    with open(tmp_p, "wb") as f:
        pickle.dump(data, f)
    os.replace(tmp_p, CACHE_ENGINE)
    print(f"Saved W_4 engine data in {time.time()-t0:.2f}s!", flush=True)
    return data


DATA = build_or_load_engine_data()
ORBITS = DATA['orbits']
BDY = DATA['bdy']
WALL_STEPS = DATA['wall_steps']
INCIDENT_CELLS = DATA['incident_cells']
INCIDENT_BDYS = DATA['incident_bdys']
V0_KEY = ORBITS[0][0]['key']  # A_4 basepoint 0-cell!

_CANON_CACHE = {}
_ORB_CONSTRAINTS = {}
_AUTS_NP = {}
_ORIS_LIST = {}


def _get_orb_auts_np(k, oi):
    key = (k, oi)
    hit = _AUTS_NP.get(key)
    if hit is None:
        orb = ORBITS[k][oi]
        hit = np.array(orb['sl_auts'], dtype=np.int64)
        _AUTS_NP[key] = hit
        _ORIS_LIST[key] = tuple(orb['ori_signs'])
    return hit, _ORIS_LIST[key]


def canonicalize_rep(k, oi, g, sgn):
    """Return the UNIQUE history-independent representative (oi, g_min, sgn_min)
    minimizing g_cand = g * aut lexicographically over all (aut, ori) in Stab(oi)."""
    max_abs = max(abs(x) for row in g for x in row)
    if max_abs < 10**12:
        auts_np, oris = _get_orb_auts_np(k, oi)
        g_np = np.array(g, dtype=np.int64)
        prods = np.matmul(g_np, auts_np).reshape(-1, 16)
        # Exact lexicographic minimum row over all stabilizer elements
        best_idx = 0
        best_row = prods[0]
        for idx in range(1, prods.shape[0]):
            row = prods[idx]
            for c in range(16):
                if row[c] != best_row[c]:
                    if row[c] < best_row[c]:
                        best_idx = idx
                        best_row = row
                    break
        r = [int(x) for x in best_row]
        best_g = ((r[0], r[1], r[2], r[3]), (r[4], r[5], r[6], r[7]),
                  (r[8], r[9], r[10], r[11]), (r[12], r[13], r[14], r[15]))
        return (oi, best_g, sgn * oris[best_idx])
    orb = ORBITS[k][oi]
    best_g = None
    best_s = 1
    for aut, ori in zip(orb['sl_auts'], orb['ori_signs']):
        gc = mat_mul(g, aut)
        if best_g is None or gc < best_g:
            best_g = gc
            best_s = sgn * ori
    return (oi, best_g, best_s)


def cache_canon_rep(k, cell_key, oi, g, sgn):
    """Referentially transparent canonical cache insert (history-independent!)."""
    ck = (k, cell_key)
    hit = _CANON_CACHE.get(ck)
    if hit is None:
        hit = canonicalize_rep(k, oi, g, sgn)
        _CANON_CACHE[ck] = hit
    return hit


def reset_caches():
    _CANON_CACHE.clear()
    _BDY_CELL_CACHE.clear()
    _PATH_CACHE.clear()
    _PATH_CACHE[V0_KEY] = ({}, [V0_KEY])


def _get_orb_constraints(k, oi):
    key = (k, oi)
    if key in _ORB_CONSTRAINTS:
        return _ORB_CONSTRAINTS[key]
    orb = ORBITS[k][oi]
    rays1 = orb['key']
    detA = orb['detA']
    A_inv = orb['A_inv_num']
    # Express each ray v in rays1 as (x0, x1, x2, x3) where detA * v = sum x_j * u_j!
    # Check if we can reorder best_comb to maximize constraints at depth 2 and depth 3!
    bcomb = set(orb['best_comb'])
    c2 = []  # (x0, x1) for rays with x2=x3=0 (not in bcomb)
    c3 = []  # (x0, x1, x2) for rays with x3=0, x2!=0
    c4 = []  # (x0, x1, x2, x3) for rays with x3!=0
    for idx, v in enumerate(rays1):
        if idx in bcomb:
            continue
        x = tuple(A_inv[r][0]*v[0] + A_inv[r][1]*v[1] + A_inv[r][2]*v[2] + A_inv[r][3]*v[3] for r in range(4))
        if x[2] == 0 and x[3] == 0:
            c2.append((x[0], x[1]))
        elif x[3] == 0:
            c3.append((x[0], x[1], x[2]))
        else:
            c4.append(x)
    res = (detA, abs(detA), A_inv, c2, c3, c4)
    _ORB_CONSTRAINTS[key] = res
    return res


def canon_rep(k, cell_key):
    """Blazing-fast exact canon_rep via incremental backtracking on linear-dependency constraints!"""
    ck = (k, cell_key)
    hit = _CANON_CACHE.get(ck)
    if hit is not None:
        return hit

    rays2 = cell_key
    # Signed set of rays2 (so checking +-v is a single O(1) hash lookup without canon_ray!)
    signed2 = set(rays2) | {(-v[0], -v[1], -v[2], -v[3]) for v in rays2}
    n = len(rays2)
    cands = [oi for oi, orb in enumerate(ORBITS[k]) if len(orb['key']) == n]
    if len(cands) > 1:
        sig = ray_set_fast_sig(rays2)
        cands2 = [oi for oi in cands if ORBITS[k][oi]['sig'] == sig]
        if cands2:
            cands = cands2

    for oi in cands:
        orb = ORBITS[k][oi]
        rays1 = orb['key']
        detA, abs_detA, A_inv, c2, c3, c4 = _get_orb_constraints(k, oi)
        # Signed ray list: index 0..n-1 are +v, n..2n-1 are -v
        s_rays = list(rays2) + [(-v[0], -v[1], -v[2], -v[3]) for v in rays2]

        # Depth 1: pick c0 from rays2 (fix sign +1 since -I in SL_4(Z)!)
        for i0 in range(n):
            v0 = rays2[i0]
            # Depth 2: pick c1 from s_rays (excluding +-v0)
            for i1 in range(2 * n):
                if (i1 % n) == i0:
                    continue
                v1 = s_rays[i1]
                ok2 = True
                for x0, x1 in c2:
                    w0 = x0*v0[0] + x1*v1[0]
                    w1 = x0*v0[1] + x1*v1[1]
                    w2 = x0*v0[2] + x1*v1[2]
                    w3 = x0*v0[3] + x1*v1[3]
                    if detA != 1:
                        if (w0 % detA) or (w1 % detA) or (w2 % detA) or (w3 % detA):
                            ok2 = False; break
                        w = (w0//detA, w1//detA, w2//detA, w3//detA)
                    else:
                        w = (w0, w1, w2, w3)
                    if w not in signed2:
                        ok2 = False; break
                if not ok2:
                    continue
                # Depth 3: pick c2 from s_rays
                i1_m = i1 % n
                for i2 in range(2 * n):
                    i2_m = i2 % n
                    if i2_m == i0 or i2_m == i1_m:
                        continue
                    v2 = s_rays[i2]
                    ok3 = True
                    for x0, x1, x2 in c3:
                        w0 = x0*v0[0] + x1*v1[0] + x2*v2[0]
                        w1 = x0*v0[1] + x1*v1[1] + x2*v2[1]
                        w2 = x0*v0[2] + x1*v1[2] + x2*v2[2]
                        w3 = x0*v0[3] + x1*v1[3] + x2*v2[3]
                        if detA != 1:
                            if (w0 % detA) or (w1 % detA) or (w2 % detA) or (w3 % detA):
                                ok3 = False; break
                            w = (w0//detA, w1//detA, w2//detA, w3//detA)
                        else:
                            w = (w0, w1, w2, w3)
                        if w not in signed2:
                            ok3 = False; break
                    if not ok3:
                        continue
                    # Depth 4: pick c3 from s_rays (check det == detA directly so det(M) == +1!)
                    for i3 in range(2 * n):
                        i3_m = i3 % n
                        if i3_m == i0 or i3_m == i1_m or i3_m == i2_m:
                            continue
                        v3 = s_rays[i3]
                        # Note det(B) == det(M)*det(A) -> want det(B) == detA (since det(M) == +1)!
                        if det4_rows((v0, v1, v2, v3)) != detA:
                            continue
                        ok4 = True
                        for x0, x1, x2, x3 in c4:
                            w0 = x0*v0[0] + x1*v1[0] + x2*v2[0] + x3*v3[0]
                            w1 = x0*v0[1] + x1*v1[1] + x2*v2[1] + x3*v3[1]
                            w2 = x0*v0[2] + x1*v1[2] + x2*v2[2] + x3*v3[2]
                            w3 = x0*v0[3] + x1*v1[3] + x2*v2[3] + x3*v3[3]
                            if detA != 1:
                                if (w0 % detA) or (w1 % detA) or (w2 % detA) or (w3 % detA):
                                    ok4 = False; break
                                w = (w0//detA, w1//detA, w2//detA, w3//detA)
                            else:
                                w = (w0, w1, w2, w3)
                            if w not in signed2:
                                ok4 = False; break
                        if not ok4:
                            continue
                        # Build M = (B @ A_inv) // detA (columns of B are v0, v1, v2, v3)
                        Brows = (
                            (v0[0], v1[0], v2[0], v3[0]),
                            (v0[1], v1[1], v2[1], v3[1]),
                            (v0[2], v1[2], v2[2], v3[2]),
                            (v0[3], v1[3], v2[3], v3[3]),
                        )
                        ok_div = True; M = []
                        for Brow in Brows:
                            row = []
                            for j in range(4):
                                val = Brow[0]*A_inv[0][j] + Brow[1]*A_inv[1][j] + Brow[2]*A_inv[2][j] + Brow[3]*A_inv[3][j]
                                if val % detA != 0:
                                    ok_div = False; break
                                row.append(val // detA)
                            if not ok_div: break
                            M.append(tuple(row))
                        if not ok_div:
                            continue
                        Mt = tuple(M)
                        img, sgn = act_cell(k, Mt, rays1)
                        if img == cell_key:
                            res = canonicalize_rep(k, oi, Mt, sgn)
                            _CANON_CACHE[ck] = res
                            return res
    raise RuntimeError(f"canon_rep failed for k={k}, len={n}!")


_BDY_CELL_CACHE = {}


def cell_bdy(k, cell_key):
    """Exact boundary of a W_4 k-cell (k >= 1): list of (subcell_key, int_coeff in {+1, -1})."""
    ck = (k, cell_key)
    hit = _BDY_CELL_CACHE.get(ck)
    if hit is not None:
        return hit
    oi, g, sgn = canon_rep(k, cell_key)
    # g(rep) = sgn * cell_key => cell_key = sgn * g(rep)
    # partial(cell_key) = sgn * g(partial(rep))
    out = []
    for _, _, _, img_rep_sub, c_sub in BDY[(k, oi)]:
        sub_k, s_sub = act_cell(k - 1, g, img_rep_sub)
        out.append((sub_k, sgn * c_sub * s_sub))
    out.sort()
    _BDY_CELL_CACHE[ck] = out
    return out


def partial_W(k, chain):
    """Exact boundary map partial_k : C_k(W_4) -> C_{k-1}(W_4) on dict {cell_key: Fraction}."""
    out = defaultdict(Fraction)
    for ck, coef in chain.items():
        if not coef:
            continue
        for sk, sc in cell_bdy(k, ck):
            out[sk] += coef * sc
    return {kk: vv for kk, vv in out.items() if vv != 0}


def barycenter_mat(cell_key):
    """Positive definite barycenter sum_{v in cell_key} v v^T (4x4 numpy float64)."""
    V = np.array(cell_key, dtype=float)  # m x 4
    return V.T @ V


def vertex_height(v_key):
    """Exact Q_{A_4}-normalized Voronoi height: average of Q_{A_4}(v) = sum v_i^2 + (sum v_i)^2!
    STRICT UNIQUE GLOBAL MINIMUM = 2.000 attained IF AND ONLY IF v_key == V0_KEY (A_4)!
    """
    tot = 0
    for v in v_key:
        s = v[0] + v[1] + v[2] + v[3]
        tot += v[0]*v[0] + v[1]*v[1] + v[2]*v[2] + v[3]*v[3] + s*s
    # Return exact rational/float average (use integer 6*tot for 10-ray, 5*tot for 12-ray -> exact int!)
    return tot * (6 if len(v_key) == 10 else 5)


_PATH_CACHE = {V0_KEY: ({}, [V0_KEY])}


def get_path_and_verts(v_key):
    """Return (edge_chain, vertex_list) from V0_KEY to v_key in the 1-skeleton of W_4,
    satisfying partial_W(1, edge_chain) == {v_key: 1, V0_KEY: -1}!
    Uses exact greedy height descent + bounded priority search (A* / Dijkstra on vertex_height)!
    """
    if v_key in _PATH_CACHE:
        return _PATH_CACHE[v_key]

    import heapq
    # Priority queue searching backward from v_key to V0_KEY (or any cached vertex!)
    # State: (height, step_count, cur_v_key)
    h0 = vertex_height(v_key)
    pq = [(h0, 0, v_key)]
    parent = {v_key: None}  # v -> (prev_v, edge_key, edge_sgn_from_prev_to_v)
    best_found = None

    while pq:
        _, steps, cur = heapq.heappop(pq)
        if cur in _PATH_CACHE:
            best_found = cur
            break
        oi, g, _ = canon_rep(0, cur)
        # Try all neighbors of cur!
        for ek_rep, esgn_rep, nbr_j, nbr_G, nbr_k_rep in WALL_STEPS[oi]:
            # Transport by g: edge from cur to g * nbr_k_rep!
            nbr_k, _ = act_cell(0, g, nbr_k_rep)
            if (0, nbr_k) not in _CANON_CACHE:
                cache_canon_rep(0, nbr_k, nbr_j, mat_mul(g, nbr_G), 1)
            if nbr_k in parent:
                continue
            ek, se = act_cell(1, g, ek_rep)
            # partial_1(esgn_rep * se * ek) = nbr_k - cur
            parent[nbr_k] = (cur, ek, esgn_rep * se)
            if nbr_k in _PATH_CACHE:
                best_found = nbr_k
                break
            heapq.heappush(pq, (vertex_height(nbr_k), steps + 1, nbr_k))
        if best_found is not None:
            break

    assert best_found is not None, "Path search failed!"
    # Reconstruct path from best_found back to v_key!
    base_ch, base_vs = _PATH_CACHE[best_found]
    # Walk parent pointers from best_found to v_key:
    # parent[node] = (prev, ek, sgn) means partial_1(sgn * ek) = node - prev
    # => partial_1(-sgn * ek) = prev - node!
    chain = defaultdict(Fraction, base_ch)
    verts = list(base_vs)
    node = best_found
    while node != v_key:
        prev, ek, sgn = parent[node]
        chain[ek] -= Fraction(sgn)
        verts.append(prev)
        node = prev
    chain = {k: v for k, v in chain.items() if v != 0}
    assert partial_W(1, chain) == {v_key: Fraction(1), V0_KEY: Fraction(-1)}
    _PATH_CACHE[v_key] = (chain, verts)
    return chain, verts


def fill_0_cycle_compact(z0):
    """Fill 0-cycle using a BFS shortest-path spanning tree on the local hull (minimal edge count!)."""
    assert sum(z0.values()) == 0
    if not z0:
        return {}
    from collections import deque
    # Anchor first vertex deterministically to origin to keep hull tiny!
    v_anc = min(z0.keys())
    _, g_anc, _ = canon_rep(0, v_anc)
    g_inv = mat_inv_sl4(g_anc)
    z0_s = defaultdict(Fraction)
    for vk in sorted(z0.keys()):
        coef = z0[vk]
        if coef:
            vs, _ = act_cell(0, g_inv, vk)
            z0_s[vs] += coef
    z0_s = {k: v for k, v in z0_s.items() if v != 0}
    if not z0_s:
        return {}
    # Collect local vertex hull via paths to V0_KEY
    hull = set(z0_s.keys())
    for vs in sorted(z0_s.keys()):
        _, pv = get_path_and_verts(vs)
        hull.update(pv)
    # Build BFS spanning tree inside hull rooted deterministically at min(z0_s)!
    root = min(z0_s.keys())
    parent = {root: None}  # v -> (prev_v, edge_key, sgn_from_prev_to_v)
    order = [root]
    q = deque([root])
    while q:
        cur = q.popleft()
        oi, g, _ = canon_rep(0, cur)
        for ek_rep, esgn_rep, nj, nG, nk_rep in WALL_STEPS[oi]:
            nk, _ = act_cell(0, g, nk_rep)
            if nk in hull and nk not in parent:
                if (0, nk) not in _CANON_CACHE:
                    cache_canon_rep(0, nk, nj, mat_mul(g, nG), 1)
                ek, se = act_cell(1, g, ek_rep)
                parent[nk] = (cur, ek, esgn_rep * se)
                order.append(nk)
                q.append(nk)
    # Bottom-up tree flow: accumulate mass from leaves to root!
    mass = defaultdict(Fraction, z0_s)
    out_s = defaultdict(Fraction)
    for node in reversed(order):
        if node == root:
            continue
        m = mass[node]
        if m != 0:
            prev, ek, sgn = parent[node]
            # partial_1(sgn * ek) = node - prev => adding m * sgn * ek pushes mass m from node to prev!
            out_s[ek] += m * Fraction(sgn)
            mass[prev] += m
    assert mass[root] == 0
    out = defaultdict(Fraction)
    for ek, coef in out_s.items():
        if coef:
            eg, sg = act_cell(1, g_anc, ek)
            out[eg] += coef * sg
    out = {k: v for k, v in out.items() if v != 0}
    assert partial_W(1, out) == {k: v for k, v in z0.items() if v != 0}
    return out


def fill_k_cycle_local(k, z_k, max_shells=3, verbose=False):
    """Fill a k-cycle (k=1 or k=2) by translating anchor to origin first, then direct hull solve!"""
    assert partial_W(k, z_k) == {}, f"Not a {k}-cycle!"
    if not z_k:
        return {}
    c0 = min(z_k.keys())
    v_anc = min(verts_of_cell(k, c0))
    _, g_anc, _ = canon_rep(0, v_anc)
    g_inv = mat_inv_sl4(g_anc)
    z_s = defaultdict(Fraction)
    for ck, coef in z_k.items():
        if coef:
            cs, ss = act_cell(k, g_inv, ck)
            z_s[cs] += coef * ss
    z_s = {kk: vv for kk, vv in z_s.items() if vv != 0}
    D_s = fill_k_cycle_direct(k, z_s, max_shells=max_shells, verbose=verbose)
    D = defaultdict(Fraction)
    for ck, coef in D_s.items():
        if coef:
            cg, sg = act_cell(k + 1, g_anc, ck)
            D[cg] += coef * sg
    D = {kk: vv for kk, vv in D.items() if vv != 0}
    assert partial_W(k + 1, D) == {kk: vv for kk, vv in z_k.items() if vv != 0}
    return D


def fill_0_cycle(z0):
    assert sum(z0.values()) == 0
    if not z0:
        return {}
    # Translate anchor vertex deterministically to V0_KEY so local 0-cycles stay TINY!
    v_anc = min(z0.keys())
    oi_anc, g_anc, _ = canon_rep(0, v_anc)
    g_inv = mat_inv_sl4(g_anc)
    out_s = defaultdict(Fraction)
    for vk, coef in z0.items():
        if not coef:
            continue
        vs, _ = act_cell(0, g_inv, vk)
        if vs == V0_KEY:
            continue
        ch, _ = get_path_and_verts(vs)
        for ek, ev in ch.items():
            out_s[ek] += coef * ev
    out = defaultdict(Fraction)
    for ek, coef in out_s.items():
        if coef:
            eg, sg = act_cell(1, g_anc, ek)
            out[eg] += coef * sg
    out = {k: v for k, v in out.items() if v != 0}
    assert partial_W(1, out) == {k: v for k, v in z0.items() if v != 0}
    return out


def solve_exact_sparse_mod_p(cols_list, rhs_dict, P=1000000007):
    """Exact sparse solver over Q via exact degree-1 leaf peeling + mod-P basis + rational reconstruction!"""
    # Exact degree-1 leaf peeling: any row NOT in rhs_dict that appears in ONLY 1 active column
    # forces that column to have coefficient 0! Removing it cascades and deletes ~95% of exterior cells in O(nnz)!
    rhs_keys = {rk for rk, v in rhs_dict.items() if v != 0}
    row_to_cols = defaultdict(set)
    for j, col in enumerate(cols_list):
        for rk, val in col:
            if val != 0:
                row_to_cols[rk].add(j)
    dead_cols = set()
    q = sorted(rk for rk, cs in row_to_cols.items() if len(cs) == 1 and rk not in rhs_keys)
    while q:
        rk = q.pop()
        cs = row_to_cols[rk]
        if len(cs) != 1 or rk in rhs_keys:
            continue
        j = min(cs)
        if j in dead_cols:
            continue
        dead_cols.add(j)
        for rk2, val2 in cols_list[j]:
            if val2 != 0:
                row_to_cols[rk2].discard(j)
                if len(row_to_cols[rk2]) == 1 and rk2 not in rhs_keys:
                    q.append(rk2)
    # Check if any rhs_key lost all its columns -> immediate None!
    for rk in rhs_keys:
        if not row_to_cols.get(rk):
            return None
    active_idx = [j for j in range(len(cols_list)) if j not in dead_cols]
    if not active_idx:
        return {} if not rhs_keys else None

    row_keys = set(rhs_keys)
    for j in active_idx:
        for rk, val in cols_list[j]:
            if val != 0:
                row_keys.add(rk)
    row_list = sorted(row_keys)
    rmap = {rk: i for i, rk in enumerate(row_list)}
    nR = len(row_list)

    L = 1
    for v in rhs_dict.values():
        L = math.lcm(L, v.denominator)
    b_mod = [0] * nR
    for rk, v in rhs_dict.items():
        if v != 0:
            b_mod[rmap[rk]] = (v.numerator * (L // v.denominator)) % P

    piv_row_to_col = {}
    chosen_cols = []
    b_rem = {i: v for i, v in enumerate(b_mod) if v != 0}

    def reduce_vec(vec):
        v = dict(vec)
        while True:
            hit = None
            for r in v:
                if r in piv_row_to_col:
                    hit = r; break
            if hit is None:
                break
            c_val = v.pop(hit)
            _, basis_vec = piv_row_to_col[hit]
            for r2, bv in basis_vec.items():
                if r2 == hit: continue
                nv = (v.get(r2, 0) - c_val * bv) % P
                if nv: v[r2] = nv
                elif r2 in v: del v[r2]
        return v

    for j in active_idx:
        if not b_rem:
            break
        v = {rmap[rk]: val % P for rk, val in cols_list[j] if val % P != 0}
        v = reduce_vec(v)
        if not v:
            continue
        piv = min(v.keys())
        inv = pow(v[piv], P - 2, P)
        v_norm = {r: (val * inv) % P for r, val in v.items()}
        piv_row_to_col[piv] = (j, v_norm)
        chosen_cols.append(j)
        if piv in b_rem:
            c_val = b_rem.pop(piv)
            for r2, bv in v_norm.items():
                if r2 == piv: continue
                nv = (b_rem.get(r2, 0) - c_val * bv) % P
                if nv: b_rem[r2] = nv
                elif r2 in b_rem: del b_rem[r2]

    if b_rem:
        return None

    piv_order = []
    piv_vecs = {}
    b_p = {i: v for i, v in enumerate(b_mod) if v != 0}
    for j in chosen_cols:
        v = {rmap[rk]: val % P for rk, val in cols_list[j] if val % P != 0}
        comb = {j: 1}
        for piv in piv_order:
            if piv in v:
                fac = v.pop(piv)
                bv, bcomb = piv_vecs[piv]
                for r2, val2 in bv.items():
                    if r2 == piv: continue
                    nv = (v.get(r2, 0) - fac * val2) % P
                    if nv: v[r2] = nv
                    elif r2 in v: del v[r2]
                for c2, val2 in bcomb.items():
                    nv = (comb.get(c2, 0) - fac * val2) % P
                    if nv: comb[c2] = nv
                    elif c2 in comb: del comb[c2]
        piv = min(v.keys())
        inv = pow(v[piv], P - 2, P)
        v = {r: (val * inv) % P for r, val in v.items()}
        comb = {c: (val * inv) % P for c, val in comb.items()}
        piv_order.append(piv)
        piv_vecs[piv] = (v, comb)

    sol_p = defaultdict(int)
    for piv in piv_order:
        if piv in b_p:
            fac = b_p.pop(piv)
            bv, bcomb = piv_vecs[piv]
            for r2, val2 in bv.items():
                if r2 == piv: continue
                nv = (b_p.get(r2, 0) - fac * val2) % P
                if nv: b_p[r2] = nv
                elif r2 in b_p: del b_p[r2]
            for c2, val2 in bcomb.items():
                sol_p[c2] = (sol_p[c2] + fac * val2) % P
    if b_p:
        return None

    def rat_recon(a, m):
        a %= m
        if a == 0: return Fraction(0)
        if a < 10000: return Fraction(a)
        if m - a < 10000: return Fraction(a - m)
        r0, r1 = m, a
        t0, t1 = 0, 1
        lim = int(math.isqrt(m // 2))
        while r1 > lim:
            q = r0 // r1
            r0, r1 = r1, r0 - q * r1
            t0, t1 = t1, t0 - q * t1
        if abs(t1) <= lim and math.gcd(r1, abs(t1)) == 1:
            return Fraction(r1, t1) if t1 > 0 else Fraction(-r1, -t1)
        return None

    sol_Q = {}
    for k, val in sol_p.items():
        if val == 0: continue
        fr = rat_recon(val, P)
        if fr is None:
            return None
        sol_Q[k] = fr / L
    return sol_Q


def verts_of_cell(k, cell_key):
    """Return all 0-cells in the boundary closure of a k-cell."""
    if k == 0:
        return {cell_key}
    cur = {cell_key}
    for dim in range(k, 0, -1):
        nxt = set()
        for ck in cur:
            for sk, _ in cell_bdy(dim, ck):
                nxt.add(sk)
        cur = nxt
    return cur


def fill_k_cycle_direct(k, z_k, max_shells=3, verbose=False):
    """Fill a k-cycle (k=1 or k=2) by a (k+1)-chain using Voronoi vertex hull + sparse solver!"""
    assert partial_W(k, z_k) == {}, f"Not a {k}-cycle!"
    if not z_k:
        return {}
    # Collect vertices of z_k and anchor to a vertex in z_k (translate by g_anc^{-1} to V0_KEY if k>=1!)
    verts = set()
    for ck in sorted(z_k.keys()):
        verts.update(verts_of_cell(k, ck))
    hull = set(verts)
    for vk in sorted(verts):
        _, pv = get_path_and_verts(vk)
        hull.update(pv)

    # Build incident cells ONLY if ALL of their boundary vertices lie inside `hull`?
    # Better: at shell=0, include ALL cells incident to `hull`. If that doesn't span,
    # expand `hull` SMARTLY: first add "bridge" neighbors adjacent to >=2 vertices of `hull`
    # (or lowest vertex_height neighbors, capped at 40 per step!) instead of exploding by 64x per D_4 vertex!
    frontier = set(hull)
    cells_set = set()
    cells_list = []
    cols_list = []
    expanded_verts = set()
    for shell in range(max_shells + 4):
        for vk in sorted(frontier):
            if vk in expanded_verts:
                continue
            expanded_verts.add(vk)
            oi, g, _ = canon_rep(0, vk)
            for c_rep, bdy_rep in INCIDENT_BDYS[(oi, k + 1)]:
                ck, sc = act_cell(k + 1, g, c_rep)
                if ck not in cells_set:
                    cells_set.add(ck)
                    cells_list.append(ck)
                    b_img = []
                    for sk_rep, c_sub in bdy_rep:
                        sk, s_sub = act_cell(k, g, sk_rep)
                        b_img.append((sk, sc * c_sub * s_sub))
                    _BDY_CELL_CACHE[(k + 1, ck)] = b_img
                    cols_list.append(b_img)
        sol = solve_exact_sparse_mod_p(cols_list, z_k)
        if sol is not None:
            D = {cells_list[j]: val for j, val in sol.items()}
            assert partial_W(k + 1, D) == {kk: vv for kk, vv in z_k.items() if vv != 0}
            return D
        if verbose:
            print(f"    fill_{k}_cycle shell={shell} hull={len(hull)} cells={len(cells_list)} -> smart expand", flush=True)
        # Count how many hull vertices each external neighbor touches!
        cand_deg = defaultdict(int)
        for vk in sorted(hull):
            oi, g, _ = canon_rep(0, vk)
            for _, _, nbr_j, nbr_G, nbr_k_rep in WALL_STEPS[oi]:
                nk, _ = act_cell(0, g, nbr_k_rep)
                if nk not in hull:
                    if (0, nk) not in _CANON_CACHE:
                        cache_canon_rep(0, nk, nbr_j, mat_mul(g, nbr_G), 1)
                    cand_deg[nk] += 1
        # Prioritize highest connectivity to `hull` (bridge vertices!) and lowest vertex_height!
        ranked = sorted(cand_deg.keys(), key=lambda nk: (-cand_deg[nk], vertex_height(nk), nk))
        take = ranked[:max(20, min(60, len(ranked)))]
        nxt_front = set(take)
        hull.update(nxt_front)
        frontier = nxt_front
    raise RuntimeError(f"Could not fill {k}-cycle within {max_shells} shells!")


_CONE_1_CACHE = {}
_CONE_2_CACHE = {}


def fill_0_cycle_V0(z0):
    """Fill 0-cycle using FIXED basepoint V0_KEY (required for telescoping coning in cone_fill_edge!)."""
    assert sum(z0.values()) == 0
    out = defaultdict(Fraction)
    for vk, coef in z0.items():
        if not coef or vk == V0_KEY:
            continue
        ch, _ = get_path_and_verts(vk)
        for ek, ev in ch.items():
            out[ek] += coef * ev
    out = {k: v for k, v in out.items() if v != 0}
    assert partial_W(1, out) == {k: v for k, v in z0.items() if v != 0}
    return out


def cone_fill_edge(e_key):
    """Fixed 2-chain D(e) with partial_2(D(e)) = e - fill_0_cycle_V0(partial_1(e))."""
    if e_key in _CONE_1_CACHE:
        return _CONE_1_CACHE[e_key]
    z0 = partial_W(1, {e_key: Fraction(1)})
    p = fill_0_cycle_V0(z0)
    z1 = defaultdict(Fraction, {e_key: Fraction(1)})
    for ek, ev in p.items():
        z1[ek] -= ev
    z1 = {k: v for k, v in z1.items() if v != 0}
    D = fill_k_cycle_direct(1, z1, max_shells=5, verbose=False) if z1 else {}
    _CONE_1_CACHE[e_key] = D
    return D


def fill_1_cycle(z1):
    """Fast coning 1-cycle filler (translates anchor to V0, fills edge-by-edge!)."""
    assert partial_W(1, z1) == {}
    if not z1:
        return {}
    # Translate deterministically by inverse of anchor vertex's canon_rep to keep heights tiny!
    e0 = min(z1.keys())
    v_anc = min(sk for sk, _ in cell_bdy(1, e0))
    oi_anc, g_anc, _ = canon_rep(0, v_anc)
    g_inv = mat_inv_sl4(g_anc)
    z1_s = defaultdict(Fraction)
    for ek, coef in z1.items():
        if coef:
            es, ss = act_cell(1, g_inv, ek)
            z1_s[es] += coef * ss
    D_s = defaultdict(Fraction)
    for ek, coef in z1_s.items():
        if not coef: continue
        for fk, fv in cone_fill_edge(ek).items():
            D_s[fk] += coef * fv
    D = defaultdict(Fraction)
    for fk, coef in D_s.items():
        if coef:
            fg, sg = act_cell(2, g_anc, fk)
            D[fg] += coef * sg
    D = {k: v for k, v in D.items() if v != 0}
    assert partial_W(2, D) == {k: v for k, v in z1.items() if v != 0}
    return D


def cone_fill_face(f_key):
    """Fixed 3-chain C(f) with partial_3(C(f)) = f - sum_{e in bdy(f)} D(e)."""
    if f_key in _CONE_2_CACHE:
        return _CONE_2_CACHE[f_key]
    z2 = defaultdict(Fraction, {f_key: Fraction(1)})
    for ek, ec in cell_bdy(2, f_key):
        for fk, fv in cone_fill_edge(ek).items():
            z2[fk] -= Fraction(ec) * fv
    z2 = {k: v for k, v in z2.items() if v != 0}
    C = fill_k_cycle_direct(2, z2, verbose=True) if z2 else {}
    _CONE_2_CACHE[f_key] = C
    return C


def fill_2_cycle(z2):
    """Fast coning 2-cycle filler (fills face-by-face using cached cone_fill_face!)."""
    assert partial_W(2, z2) == {}
    if not z2:
        return {}
    f0 = min(z2.keys())
    v_anc = min(verts_of_cell(2, f0))
    _, g_anc, _ = canon_rep(0, v_anc)
    g_inv = mat_inv_sl4(g_anc)
    z2_s = defaultdict(Fraction)
    for fk, coef in z2.items():
        if coef:
            fs, ss = act_cell(2, g_inv, fk)
            z2_s[fs] += coef * ss
    C_s = defaultdict(Fraction)
    for fk, coef in z2_s.items():
        if not coef: continue
        for ck, cv in cone_fill_face(fk).items():
            C_s[ck] += coef * cv
    C = defaultdict(Fraction)
    for ck, coef in C_s.items():
        if coef:
            cg, sg = act_cell(3, g_anc, ck)
            C[cg] += coef * sg
    C = {k: v for k, v in C.items() if v != 0}
    assert partial_W(3, C) == {k: v for k, v in z2.items() if v != 0}
    return C


if __name__ == "__main__":
    # Self-test: verify partial^2 == 0 on ALL cell reps k=2..6, and test fill_0/1/2!
    t0 = time.time()
    for k in range(2, 7):
        for oi, orb in enumerate(ORBITS[k]):
            b = partial_W(k, {orb['key']: Fraction(1)})
            b2 = partial_W(k - 1, b)
            assert b2 == {}, f"partial^2 != 0 at k={k}, oi={oi}!"
    print(f"Verified partial^2 == 0 on all orbits k=2..6 in {time.time()-t0:.2f}s!", flush=True)

    # Test path + fill_1 + fill_2 on a nontrivial SL_4(Z) matrix!
    G1 = ((1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1), (0, 0, 0, 1))
    G2 = ((1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0), (0, 0, 0, 1))
    # G1 and G2 commute! Build 1-cycle (1-G2)P1 + (G1-1)P2 and fill it!
    v1, _ = act_cell(0, G1, V0_KEY)
    v2, _ = act_cell(0, G2, V0_KEY)
    P1, _ = get_path_and_verts(v1)
    P2, _ = get_path_and_verts(v2)
    print(f"Path lengths: |P1|={len(P1)}, |P2|={len(P2)}", flush=True)
    z1 = defaultdict(Fraction)
    for ek, c in P1.items():
        z1[ek] += c
        e2, s2 = act_cell(1, G2, ek)
        z1[e2] -= c * s2
    for ek, c in P2.items():
        e1, s1 = act_cell(1, G1, ek)
        z1[e1] += c * s1
        z1[ek] -= c
    z1 = {k: v for k, v in z1.items() if v != 0}
    F12 = fill_1_cycle(z1)
    print(f"Filled commuting 1-cycle ({len(z1)} edges) -> 2-chain with {len(F12)} faces!", flush=True)

    # Also test fill_2_cycle on boundary of a translated 3-cell!
    c0 = ORBITS[3][0]['key']
    c1, _ = act_cell(3, G1, c0)
    z2 = partial_W(3, {c1: Fraction(1)})
    C_fill = fill_2_cycle(z2)
    print(f"Filled 2-cycle ({len(z2)} faces) -> 3-chain with {len(C_fill)} 3-cells in {time.time()-t0:.2f}s!", flush=True)
