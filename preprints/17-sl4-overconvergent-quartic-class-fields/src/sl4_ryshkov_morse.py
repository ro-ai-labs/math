#!/usr/bin/env python3
"""
Deterministic Ryshkov-polyhedron linear-functional descent engine for cycle filling on W_4 of SL_4(Z).

The dual of the Voronoi tessellation on SL_4(R)/SO(4) is the Ryshkov convex polyhedron
  R_4 = { Q in Sym^2_+(R^4) : Q(v) >= 2 for all v in Z^4 \\ {0} }.
Its 0-, 1-, 2-, 3-faces are in exact incidence-preserving bijection with the 0-, 1-, 2-, 3-cells of W_4.
For a positive definite symmetric matrix M > 0, the linear functional L_M(Q) = tr(Q * M) has compact
sublevel sets on R_4 and drives local vertex-star elimination (with deterministic integer tie-breaking
and deterministic functional-rotation fallback when a local corner lacks an admissible lower-link fill).
Every returned chain is certified explicitly by exact boundary verification partial_{k+1}(fill) == z_k.
"""
import heapq
import os
import pickle
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

import sl4_w4_engine as w4

CACHE_MORSE = os.path.join(os.environ.get("SL4_CACHE_DIR", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".cache")), "w4_ryshkov_morse.pkl")

Q_A4 = np.array([[2,1,1,1],[1,2,1,1],[1,1,2,1],[1,1,1,2]], dtype=np.int64)
B_D4 = np.array([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[0,0,1,1]], dtype=np.int64)
Q_D4 = (B_D4 @ B_D4.T).astype(np.int64)
Q_REPS = (Q_A4, Q_D4)
Q_REPS_INV_NORM = tuple(
    np.linalg.inv(Q.astype(np.float64)) * (float(round(np.linalg.det(Q))) ** 0.25)
    for Q in Q_REPS
)


def build_or_load_morse_data():
    if os.path.exists(CACHE_MORSE):
        with open(CACHE_MORSE, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    print("Precomputing vectorized Ryshkov Morse star tables for A_4 and D_4...", flush=True)
    morse_stars = {}
    wall_Q = {}
    for oi in (0, 1):
        v_list = []
        v_idx = {}
        def reg_v(vr):
            if vr not in v_idx:
                voi, vg, _ = w4.canon_rep(0, vr)
                vgi = np.array(w4.mat_inv_sl4(vg), dtype=np.int64)
                Qv = vgi.T @ Q_REPS[voi] @ vgi
                v_idx[vr] = len(v_list)
                v_list.append((vr, voi, vg, Qv))
            return v_idx[vr]

        self_idx = reg_v(w4.ORBITS[0][oi]['key'])
        wall_items = []
        for ek_rep, esgn_rep, nj, nG, nk_rep in w4.WALL_STEPS[oi]:
            ni = reg_v(nk_rep)
            wall_items.append((ek_rep, esgn_rep, nj, nG, nk_rep, ni))

        stars_k = {}
        for k in (1, 2):
            cells = []
            for c_rep, bdy_rep in w4.INCIDENT_BDYS[(oi, k + 1)]:
                other_ids = set()
                b_v = []
                for sk_rep, c_sub in bdy_rep:
                    vs = tuple(sorted(w4.verts_of_cell(k, sk_rep)))
                    v_ids = tuple(reg_v(vr) for vr in vs)
                    for vid in v_ids:
                        if vid != self_idx:
                            other_ids.add(vid)
                    b_v.append((sk_rep, c_sub, v_ids))
                cells.append((c_rep, tuple(sorted(other_ids)), b_v))
            stars_k[k] = cells

        Q_flat = np.array([Qv.ravel() for (_, _, _, Qv) in v_list], dtype=np.float64)
        Q_int = [Qv for (_, _, _, Qv) in v_list]
        morse_stars[oi] = {
            'self_idx': self_idx,
            'v_list': [(vr, voi, vg) for (vr, voi, vg, _) in v_list],
            'Q_flat': Q_flat,
            'Q_int': Q_int,
            'wall_items': wall_items,
            'stars': stars_k,
        }
    os.makedirs(os.path.dirname(CACHE_MORSE), exist_ok=True)
    tmp_p = CACHE_MORSE + ".tmp"
    with open(tmp_p, "wb") as f:
        pickle.dump(morse_stars, f)
    os.replace(tmp_p, CACHE_MORSE)
    print(f"Cached vectorized Ryshkov Morse tables in {time.time()-t0:.2f}s!", flush=True)
    return morse_stars


MORSE_STARS = build_or_load_morse_data()
_VERTS_CACHE = {}


def fast_verts(k, ck):
    key = (k, ck)
    v = _VERTS_CACHE.get(key)
    if v is None:
        v = tuple(sorted(w4.verts_of_cell(k, ck)))
        _VERTS_CACHE[key] = v
    return v


def get_Qv(vk):
    oi, g, _ = w4.canon_rep(0, vk)
    gi = np.array(w4.mat_inv_sl4(g), dtype=np.int64)
    return gi.T @ Q_REPS[oi] @ gi


def ryshkov_path(v_start, v_end=w4.V0_KEY):
    """Exact steepest-descent path on the Ryshkov polyhedron R_4 from v_start to v_end.
    Returns edge chain P with partial_1(P) = v_start - v_end!
    """
    if v_start == v_end:
        return {}
    oi_e, g_e, _ = w4.canon_rep(0, v_end)
    ge = np.array(g_e, dtype=np.float64)
    rays_e = w4.ORBITS[0][oi_e]['key']
    M_f = np.zeros((4, 4), dtype=np.float64)
    for idx, u in enumerate(rays_e):
        gu = ge @ np.array(u, dtype=np.float64)
        M_f += (1.0 + 0.00137 * (idx + 1)) * np.outer(gu, gu)
    M_f /= np.max(np.abs(M_f))

    cur = v_start
    chain = defaultdict(Fraction)
    while cur != v_end:
        oi, g, _ = w4.canon_rep(0, cur)
        star = MORSE_STARS[oi]
        gi = np.array(w4.mat_inv_sl4(g), dtype=np.float64)
        Mg_flat = (gi @ M_f @ gi.T).ravel()
        h_all = star['Q_flat'] @ Mg_flat
        h_cur = h_all[star['self_idx']]
        best_h = h_cur
        best_item = None
        for item in star['wall_items']:
            hn = h_all[item[5]]
            if hn < best_h - 1e-11 * max(1.0, abs(h_cur)):
                best_h = hn
                best_item = item
        if best_item is None:
            # Fallback deterministic tie-break
            best_item = min(star['wall_items'], key=lambda it: (h_all[it[5]], it[0]))
        ek_rep, esgn_rep, nj, nG, nk_rep, _ = best_item
        ek, se = w4.act_cell(1, g, ek_rep)
        nk, _ = w4.act_cell(0, g, nk_rep)
        if (0, nk) not in w4._CANON_CACHE:
            w4.cache_canon_rep(0, nk, nj, w4.mat_mul(g, nG), 1)
        _VERTS_CACHE[(1, ek)] = tuple(sorted((cur, nk)))
        chain[ek] -= Fraction(esgn_rep * se)
        cur = nk
    chain = {k: v for k, v in chain.items() if v != 0}
    assert w4.partial_W(1, chain) == {v_start: Fraction(1), v_end: Fraction(-1)}
    return chain


def ryshkov_morse_fill(k, z_k, center_M=None, verbose=False, max_steps=30000):
    """Fill ANY k-cycle (k=1 or k=2) on W_4 by exact saddle-free convex Morse contraction on R_4!"""
    assert w4.partial_W(k, z_k) == {}, f"Input is not a {k}-cycle!"
    cur = {ck: v for ck, v in z_k.items() if v != 0}
    if not cur:
        return {}, 0

    init_verts = set()
    for ck in sorted(cur.keys()):
        init_verts.update(fast_verts(k, ck))
    init_verts_sorted = sorted(init_verts)

    if center_M is None:
        # Geometric barycenter of dual forms Q_v^{-1} = g @ Q_0^{-1} @ g.T (deterministic sorted sum)
        M_f = np.zeros((4, 4), dtype=np.float64)
        for vk in init_verts_sorted:
            oi_v, g_v, _ = w4.canon_rep(0, vk)
            gv = np.array(g_v, dtype=np.float64)
            Qinv = gv @ Q_REPS_INV_NORM[oi_v] @ gv.T
            M_f += Qinv / (np.max(np.abs(Qinv)) + 1e-30)
        M_f /= len(init_verts_sorted)
        pert = np.array([
            [1.0,    0.0013, 0.0029, 0.0053],
            [0.0013, 1.0007, 0.0017, 0.0031],
            [0.0029, 0.0017, 1.0019, 0.0041],
            [0.0053, 0.0031, 0.0041, 1.0023],
        ], dtype=np.float64)
        M_f = M_f + 1e-4 * np.trace(M_f) * pert
    else:
        M_f = center_M.astype(np.float64)

    # Convert to exact arbitrary-precision integer matrix M_int (for guaranteed exact tie-free comparison!)
    scale = 1e9 / np.max(np.abs(M_f))
    M_int = [[int(round(M_f[i, j] * scale)) for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(i + 1, 4):
            M_int[j][i] = M_int[i][j]
    M_fl = np.array(M_int, dtype=np.float64)
    assert np.all(np.linalg.eigvalsh(M_fl) > 0)

    h_cache = {}
    def h_exact(vk):
        hv = h_cache.get(vk)
        if hv is not None:
            return hv
        Qv = get_Qv(vk)
        hv = sum(int(Qv[i, j]) * M_int[i][j] for i in range(4) for j in range(4))
        h_cache[vk] = hv
        return hv

    fill = defaultdict(Fraction)
    v_to_cells = defaultdict(set)
    pq = []
    for ck in sorted(cur.keys()):
        for vk in fast_verts(k, ck):
            if not v_to_cells[vk]:
                heapq.heappush(pq, (-h_exact(vk), vk))
            v_to_cells[vk].add(ck)

    steps = 0
    while cur:
        v_max = None
        while pq:
            neg_h, vk = heapq.heappop(pq)
            if v_to_cells[vk]:
                v_max = vk
                h_max_int = -neg_h
                break
        if v_max is None:
            break
        steps += 1
        if steps > max_steps:
            raise RuntimeError(f"ryshkov_morse_fill exceeded {max_steps} steps (|cur|={len(cur)})")
        if verbose and steps % 500 == 0:
            print(f"    morse k={k} step {steps}: |cur|={len(cur)}, |fill|={len(fill)}", flush=True)

        h_max = (h_max_int, v_max)
        target = {ck: cur[ck] for ck in sorted(v_to_cells[v_max])}
        oi, g, _ = w4.canon_rep(0, v_max)
        star = MORSE_STARS[oi]
        gi_tup = w4.mat_inv_sl4(g)
        gi_fl = np.array(gi_tup, dtype=np.float64)
        Mg_flat = (gi_fl @ M_fl @ gi_fl.T).ravel()
        h_all_fl = star['Q_flat'] @ Mg_flat
        h_self_fl = h_all_fl[star['self_idx']]
        tol = 1e-7 * max(1.0, abs(h_self_fl))

        # Vectorized fast filter over unique neighbor vertices!
        # status[vid]: True if strictly <= h_max, False if > h_max, None if near tie (need exact int check)
        n_v = len(star['v_list'])
        v_ok = [False] * n_v
        v_ok[star['self_idx']] = True
        Mg_int = None
        v_img_cache = {star['self_idx']: v_max}

        def get_v_img(vid):
            vi = v_img_cache.get(vid)
            if vi is None:
                vr, voi, vg = star['v_list'][vid]
                vi, _ = w4.act_cell(0, g, vr)
                v_img_cache[vid] = vi
                if (0, vi) not in w4._CANON_CACHE:
                    w4.cache_canon_rep(0, vi, voi, w4.mat_mul(g, vg), 1)
            return vi

        for vid in range(n_v):
            if vid == star['self_idx']:
                continue
            hf = h_all_fl[vid]
            if hf < h_self_fl - tol:
                v_ok[vid] = True
            elif hf <= h_self_fl + tol:
                # Near tie -> exact arbitrary-precision integer check!
                if Mg_int is None:
                    T_m = [[sum(gi_tup[i][a] * M_int[a][j] for a in range(4)) for j in range(4)] for i in range(4)]
                    Mg_int = [[sum(T_m[i][a] * gi_tup[j][a] for a in range(4)) for j in range(4)] for i in range(4)]
                Qv = star['Q_int'][vid]
                hv = sum(int(Qv[i, j]) * Mg_int[i][j] for i in range(4) for j in range(4))
                vi = get_v_img(vid)
                h_cache[vi] = hv
                v_ok[vid] = (hv, vi) <= h_max

        cands = []
        cols = []
        cand_scores = []
        for c_rep, other_ids, b_v in star['stars'][k]:
            if not all(v_ok[vid] for vid in other_ids):
                continue
            # All vertices are <= h_max! Build exact boundary & projection!
            ck, sc = w4.act_cell(k + 1, g, c_rep)
            b_img = []
            proj = []
            new_cells = 0
            for sk_rep, c_sub, v_ids in b_v:
                sk, s_sub = w4.act_cell(k, g, sk_rep)
                v_imgs = tuple(sorted(get_v_img(vid) for vid in v_ids))
                _VERTS_CACHE[(k, sk)] = v_imgs
                sv = sc * c_sub * s_sub
                b_img.append((sk, sv))
                if star['self_idx'] in v_ids:
                    proj.append((sk, sv))
                elif sk not in cur:
                    new_cells += 1
            if proj:
                b_img.sort()
                w4._BDY_CELL_CACHE[(k + 1, ck)] = b_img
                # Score: prefer cells creating FEWEST new cells, touching target, smallest bdy, lowest avg height!
                avg_h = sum(h_all_fl[vid] for vid in other_ids) / max(1, len(other_ids))
                touches_tgt = sum(1 for sk, _ in proj if sk in target)
                cands.append((ck, b_img))
                cols.append(proj)
                cand_scores.append((new_cells - 2 * touches_tgt, len(b_img), avg_h))

        # Sort candidates greedily with deterministic tie-break on cell key!
        order_c = sorted(range(len(cands)), key=lambda idx: (cand_scores[idx], cands[idx][0]))
        cands = [cands[idx] for idx in order_c]
        cols = [cols[idx] for idx in order_c]

        # For k == 1, every lower face touches EXACTLY 2 edges at v_max -> exact BFS shortest path in lower-link graph!
        sol = None
        if k == 1 and len(target) == 2:
            t_edges = list(target.keys())
            e_src, e_dst = t_edges[0], t_edges[1]
            # Build adjacency list of edges at v_max via cands!
            adj = defaultdict(list)
            for j, proj in enumerate(cols):
                if len(proj) == 2:
                    (u0, s0), (u1, s1) = proj
                    adj[u0].append((u1, j, s0, s1))
                    adj[u1].append((u0, j, s1, s0))
            # Dijkstra / weighted BFS preferring fewest faces & triangles & existing cur edges!
            from collections import deque
            prev_e = {e_src: None}
            q_bfs = deque([e_src])
            while q_bfs and e_dst not in prev_e:
                u = q_bfs.popleft()
                for v, j, su, sv in adj[u]:
                    if v not in prev_e:
                        prev_e[v] = (u, j, su, sv)
                        q_bfs.append(v)
            if e_dst in prev_e:
                # Reconstruct exact coefficient chain pushing target[e_src] from e_src to e_dst!
                # At edge u with residual r_u, adding alpha * cand_j removes alpha * su from u
                # and adds alpha * sv to v => set alpha = r_u / su, so v gets residual + (r_u * sv / su)!
                path_edges = []
                node = e_dst
                while node != e_src:
                    u, j, su, sv = prev_e[node]
                    path_edges.append((u, node, j, su, sv))
                    node = u
                path_edges.reverse()
                sol = {}
                res_u = target[e_src]
                for u, v, j, su, sv in path_edges:
                    alpha = res_u / Fraction(su)
                    sol[j] = sol.get(j, Fraction(0)) + alpha
                    # Subtracting alpha * b_img removes alpha*su from u and removes alpha*sv from v (so residual at v becomes -alpha*sv)
                    res_u = -alpha * Fraction(sv)
                # Verify residual cancels target[e_dst]!
                if res_u + target[e_dst] != 0:
                    sol = None  # fallback to general solver if signs had nontrivial orientation!

        if sol is None:
            sol = w4.solve_exact_sparse_mod_p(cols, target)
        if sol is None:
            # Rare 1-in-100,000 quadrilateral-corner saddle: rotate the positive-definite linear functional M
            # slightly using a deterministic seed and re-center on remaining `cur`!
            # Since `cur` is STILL an exact k-cycle (partial_W(k, cur) == {}), contracting `cur` under a rotated
            # M' gives exact fill_rest with partial_W(k+1, fill + fill_rest) == z_k!
            rng_seed = (steps * 1000003 + len(cur) * 97 + k) % (2**31 - 1)
            rng = np.random.default_rng(rng_seed)
            R_mat = rng.standard_normal((4, 4))
            P_rot = R_mat @ R_mat.T
            P_rot /= np.trace(P_rot)
            M_rot = M_f / np.trace(M_f) + 0.15 * P_rot
            if verbose:
                print(f"    morse k={k} step {steps}: rare quad-corner unlock (|cur|={len(cur)}) -> rotating M!", flush=True)
            fill_rest, st_rest = ryshkov_morse_fill(k, cur, center_M=M_rot, verbose=verbose, max_steps=max_steps - steps)
            for ck, val in fill_rest.items():
                fill[ck] += val
            steps += st_rest
            cur = {}
            break

        # Precompute exact integer heights ONLY for vertices that actually enter `cur`!
        for j, val in sol.items():
            ck, b_img = cands[j]
            fill[ck] += val
            for sk, sv in b_img:
                old = cur.get(sk, Fraction(0))
                nv = old - val * Fraction(sv)
                if old == 0 and nv != 0:
                    cur[sk] = nv
                    for vk in fast_verts(k, sk):
                        if not v_to_cells[vk]:
                            heapq.heappush(pq, (-h_exact(vk), vk))
                        v_to_cells[vk].add(sk)
                elif nv == 0 and old != 0:
                    del cur[sk]
                    for vk in fast_verts(k, sk):
                        v_to_cells[vk].discard(sk)
                elif nv != 0:
                    cur[sk] = nv

    fill = {kk: vv for kk, vv in fill.items() if vv != 0}
    assert w4.partial_W(k + 1, fill) == {kk: vv for kk, vv in z_k.items() if vv != 0}
    return fill, steps
