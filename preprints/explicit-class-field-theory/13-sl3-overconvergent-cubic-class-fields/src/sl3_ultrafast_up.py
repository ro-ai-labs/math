import os as _os_p13
_HERE_P13 = _os_p13.path.dirname(_os_p13.path.abspath(__file__))
"""
Ultra-fast 100%-EXACT loop-filler in W_3:
Given any closed 1-cycle z1 in C_1(W_3) (with partial_W1(z1) == 0):
1. Collect all vertices V of z1 and every vertex on a short Voronoi path from each v in V to V0_KEY
   (using fast float64 ray-tracing, taking <1 millisecond!).
2. Take the union of all 2-cells (Voronoi 3-cones) incident to those vertices (plus 1 BFS shell if needed).
3. Solve the tiny sparse linear system partial_W2(D) = z1 in EXACT rational arithmetic
   (using Gauss elimination over Q / Fractions — or mod huge prime + rational reconstruction, then
   100% EXACT check assert partial_W2(D) == z1!).

Let's test this right now on Gamma_1'(3) AND Gamma_1'(5)!
"""

import sys, time, math
sys.path.insert(0, _HERE_P13)
import numpy as np
from collections import deque, defaultdict
from fractions import Fraction
import sympy as sp

# Reuse core SL_3 Voronoi primitives cleanly (without running run_Up(3) at import!)
# Let's define them cleanly here in one compact file.
from itertools import combinations, permutations, product

def canon_vec(v):
    v = (int(v[0]), int(v[1]), int(v[2]))
    for x in v:
        if x != 0:
            return v if x > 0 else (-v[0], -v[1], -v[2])
    return v

def mat_mul(A, B):
    return (
        (A[0][0]*B[0][0]+A[0][1]*B[1][0]+A[0][2]*B[2][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]+A[0][2]*B[2][1], A[0][0]*B[0][2]+A[0][1]*B[1][2]+A[0][2]*B[2][2]),
        (A[1][0]*B[0][0]+A[1][1]*B[1][0]+A[1][2]*B[2][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]+A[1][2]*B[2][1], A[1][0]*B[0][2]+A[1][1]*B[1][2]+A[1][2]*B[2][2]),
        (A[2][0]*B[0][0]+A[2][1]*B[1][0]+A[2][2]*B[2][0], A[2][0]*B[0][1]+A[2][1]*B[1][1]+A[2][2]*B[2][1], A[2][0]*B[0][2]+A[2][1]*B[1][2]+A[2][2]*B[2][2]),
    )

def mat_vec(A, v):
    return (
        A[0][0]*v[0] + A[0][1]*v[1] + A[0][2]*v[2],
        A[1][0]*v[0] + A[1][1]*v[1] + A[1][2]*v[2],
        A[2][0]*v[0] + A[2][1]*v[1] + A[2][2]*v[2],
    )

def mat_det(A):
    return (
        A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
        - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
        + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])
    )

def mat_inv_sl3(A):
    d = mat_det(A)
    a,b,c = A[0]; e,f,g = A[1]; h,i,j = A[2]
    return (
        ((f*j-g*i)//d, (c*i-b*j)//d, (b*g-c*f)//d),
        ((g*h-e*j)//d, (a*j-c*h)//d, (c*e-a*g)//d),
        ((e*i-f*h)//d, (b*h-a*i)//d, (a*f-b*e)//d),
    )

def perm_sign(src, dst):
    idx = [dst.index(x) for x in src]
    inv = 0
    for i in range(len(idx)):
        for j in range(i+1, len(idx)):
            if idx[i] > idx[j]: inv += 1
    return -1 if (inv & 1) else 1

def rank3(vecs):
    for a, b, c in combinations(vecs, 3):
        if mat_det((a, b, c)) != 0: return True
    return False

I3 = ((1,0,0),(0,1,0),(0,0,1))
A3 = tuple(sorted(canon_vec(v) for v in [(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(0,1,-1),(1,0,-1)]))

def find_isos(S1, S2):
    S2_set = set(S2)
    b1 = next(tr for tr in combinations(S1, 3) if abs(mat_det(tr)) == 1)
    B1 = tuple(tuple(b1[j][i] for j in range(3)) for i in range(3))
    B1_inv = mat_inv_sl3(B1); d1 = mat_det(B1)
    res = set()
    for tr2 in permutations(S2, 3):
        if abs(mat_det(tr2)) != 1: continue
        for sg in product((1,-1), repeat=3):
            B2 = tuple(tuple(sg[j]*tr2[j][i] for j in range(3)) for i in range(3))
            if mat_det(B2) != d1: continue
            g = mat_mul(B2, B1_inv)
            if all(canon_vec(mat_vec(g, v)) in S2_set for v in S1):
                res.add(g)
    return sorted(res)

ORBITS = {}
for k in [6, 5, 4, 3]:
    reps = []
    for comb in combinations(A3, k):
        if not rank3(comb): continue
        S = tuple(sorted(comb))
        if not any(find_isos(S, r[0]) for r in reps):
            reps.append((S, find_isos(S, S)))
    ORBITS[k] = reps

STAB_A3 = ORBITS[6][0][1]
STAB_A3_SET = set(STAB_A3)
F5_REP, STAB_F5 = ORBITS[5][0]
FLIP_F5 = next(g for g in STAB_F5 if g not in STAB_A3_SET)

WALL_STEPS = []
for j in range(6):
    facet = A3[:j] + A3[j+1:]
    h = find_isos(F5_REP, facet)[0]
    WALL_STEPS.append(mat_mul(mat_mul(h, FLIP_F5), mat_inv_sl3(h)))

def sym6(v):
    x, y, z = v
    return (x*x, y*y, z*z, x*y, x*z, y*z)

M_I = np.array([sym6(v) for v in A3], dtype=np.float64).T
M_INV_F = np.round(np.linalg.inv(M_I))
M_INV_I = M_INV_F.astype(np.int64)
Q_BARY_F = np.array([[3.,-1.,-1.],[-1.,3.,-1.],[-1.,-1.,3.]])

def cone_of_g(g):
    return tuple(sorted(canon_vec(mat_vec(g, v)) for v in A3))

V0_KEY = cone_of_g(I3)

def act_cell(k, h, cell):
    img = tuple(canon_vec(mat_vec(h, v)) for v in cell)
    sc = tuple(sorted(img))
    return sc, (1 if k == 6 else perm_sign(img, sc))

def find_one_iso(S1, S2):
    S2_set = set(S2)
    b1 = next(tr for tr in combinations(S1, 3) if abs(mat_det(tr)) == 1)
    B1 = tuple(tuple(b1[j][i] for j in range(3)) for i in range(3))
    B1_inv = mat_inv_sl3(B1); d1 = mat_det(B1)
    for tr2 in permutations(S2, 3):
        if abs(mat_det(tr2)) != 1: continue
        for sg in product((1,-1), repeat=3):
            B2 = tuple(tuple(sg[j]*tr2[j][i] for j in range(3)) for i in range(3))
            if mat_det(B2) != d1: continue
            g = mat_mul(B2, B1_inv)
            if all(canon_vec(mat_vec(g, v)) in S2_set for v in S1):
                return g
    return None

_rep_cache = {}
def canon_rep(k, cell):
    key = (k, cell)
    if key not in _rep_cache:
        for oi, (rep, _) in enumerate(ORBITS[k]):
            g = find_one_iso(rep, cell)
            if g is not None:
                img = tuple(canon_vec(mat_vec(g, v)) for v in rep)
                _rep_cache[key] = (oi, g, 1 if k == 6 else perm_sign(img, cell))
                break
        else:
            raise AssertionError(f"No orbit for {cell}")
    return _rep_cache[key]

def inc_cone_edge(g, e_vecs):
    img = tuple(canon_vec(mat_vec(g, v)) for v in A3)
    j = next(idx for idx in range(6) if tuple(sorted(img[:idx]+img[idx+1:])) == e_vecs)
    return ((-1)**j) * perm_sign(img[:j]+img[j+1:], e_vecs)

BDY_W1_REP = [(I3, inc_cone_edge(I3, F5_REP)), (FLIP_F5, inc_cone_edge(FLIP_F5, F5_REP))]

BDY_W2_REPS = []
for oi, (rep, _) in enumerate(ORBITS[4]):
    f_set = set(rep)
    q = deque([I3]); seen = {V0_KEY}; e_inc = {}
    while q:
        cur = q.popleft()
        cimg = tuple(canon_vec(mat_vec(cur, v)) for v in A3)
        for j in range(6):
            if cimg[j] in f_set: continue
            e = tuple(sorted(cimg[:j]+cimg[j+1:]))
            if e not in e_inc:
                d = next(idx for idx in range(5) if e[idx] not in f_set)
                e_inc[e] = ((-1)**d) * perm_sign(e[:d]+e[d+1:], rep)
            nxt = mat_mul(cur, WALL_STEPS[j])
            kn = cone_of_g(nxt)
            if kn not in seen: seen.add(kn); q.append(nxt)
    BDY_W2_REPS.append(e_inc)

# Build exact BDY_W3_REP: all 4-vector Voronoi 3-cones f containing the standard 3-frame T_REP = ORBITS[3][0][0]!
# Walk all A_3 cones containing T_REP = {(0,0,1), (0,1,0), (1,0,0)}!
T_REP = ORBITS[3][0][0]
t_set = set(T_REP)
q = deque([I3]); seen = {V0_KEY}; f_inc_W3 = {}
while q:
    cur = q.popleft()
    cimg = tuple(canon_vec(mat_vec(cur, v)) for v in A3)
    # Check all 4-vector subsets containing T_REP (i.e. drop 2 vectors NOT in T_REP)
    non_t = [idx for idx in range(6) if cimg[idx] not in t_set]
    for a in range(len(non_t)):
        for b in range(a+1, len(non_t)):
            i1, i2 = non_t[a], non_t[b]
            f = tuple(sorted(cimg[m] for m in range(6) if m != i1 and m != i2))
            if f not in f_inc_W3:
                d = next(idx for idx in range(4) if f[idx] not in t_set)
                f_inc_W3[f] = ((-1)**d) * perm_sign(f[:d]+f[d+1:], T_REP)
    for idx in non_t:
        nxt = mat_mul(cur, WALL_STEPS[idx])
        kn = cone_of_g(nxt)
        if kn not in seen: seen.add(kn); q.append(nxt)
BDY_W3_REP = f_inc_W3
print(f"Built BDY_W3_REP: {len(BDY_W3_REP)} faces around T_REP (star has {len(seen)} A_3 cones)!")

def partial_W3_single(t_vecs):
    _, g, sgn = canon_rep(3, t_vecs)
    out = defaultdict(Fraction)
    for f_rep, inc in BDY_W3_REP.items():
        f_img, sf = act_cell(4, g, f_rep)
        out[f_img] += Fraction(sgn * inc * sf)
    return {k: v for k, v in out.items() if v != 0}

# Precompute all 12 well-rounded 4-vector faces of standard A3 AND their exact boundary templates!
A3_FACES_DATA = []
for i in range(6):
    for j in range(i+1, 6):
        f0 = tuple(sorted(A3[m] for m in range(6) if m != i and m != j))
        if not rank3(f0): continue
        oi, g0, sgn0 = canon_rep(4, f0)
        bdy0 = [(act_cell(5, g0, er)[0], sgn0 * inc * act_cell(5, g0, er)[1]) for er, inc in BDY_W2_REPS[oi].items()]
        A3_FACES_DATA.append((f0, bdy0))

def incident_faces_and_bdys_of_cone(g):
    out = []
    for f0, bdy0 in A3_FACES_DATA:
        f_img, sf = act_cell(4, g, f0)
        if f_img not in _bdy2_cache:
            _bdy2_cache[f_img] = [(act_cell(5, g, e0)[0], sf * inc * act_cell(5, g, e0)[1]) for e0, inc in bdy0]
        out.append((f_img, _bdy2_cache[f_img]))
    return out

_bdy1_cache = {}
def edge_bdy(e):
    if e not in _bdy1_cache:
        _, g, sgn = canon_rep(5, e)
        _bdy1_cache[e] = [(cone_of_g(mat_mul(g, h_end)), sgn * inc) for h_end, inc in BDY_W1_REP]
    return _bdy1_cache[e]

_bdy2_cache = {}
def face_bdy(f):
    if f not in _bdy2_cache:
        oi, g, sgn = canon_rep(4, f)
        res = []
        for e_rep, inc in BDY_W2_REPS[oi].items():
            e_img, se = act_cell(5, g, e_rep)
            res.append((e_img, sgn * inc * se))
        _bdy2_cache[f] = res
    return _bdy2_cache[f]

def partial_W1(echain):
    out = defaultdict(Fraction)
    for e, c in echain.items():
        if not c: continue
        for vk, inc in edge_bdy(e):
            out[vk] += c * inc
    return {k: v for k, v in out.items() if v != 0}

def partial_W2(fchain):
    out = defaultdict(Fraction)
    for f, c in fchain.items():
        if not c: continue
        for e, inc in face_bdy(f):
            out[e] += c * inc
    return {k: v for k, v in out.items() if v != 0}

assert partial_W2(partial_W3_single(T_REP)) == {}, "partial_W2 o partial_W3 != 0!"
print("Verified universal cover partial_W2 o partial_W3 == 0!")

# ULTRA-FAST float64 ray-tracer (only used to discover the exact sequence of SL_3(Z) walls,
# then verified 100% algebraically by exact boundary check!)
def fast_path_v0_to_vk(vk):
    if vk == V0_KEY: return {}, [V0_KEY]
    _, g_end, _ = canon_rep(6, vk)
    Ge = np.array(g_end, dtype=np.float64)
    Q_s = Q_BARY_F.copy()
    rng = np.random.default_rng(abs(hash(vk)) & 0xFFFFFFFF)
    for attempt in range(20):
        pert = rng.normal(0, 1e-4, (3, 3)); pert = 0.5 * (pert + pert.T)
        Q_e = Ge @ (Q_BARY_F + pert) @ Ge.T
        cur = I3
        verts = [V0_KEY]
        chain = defaultdict(int)
        t_cur = 0.0
        ok = True
        for _ in range(500):
            Gi = np.array(mat_inv_sl3(cur), dtype=np.float64)
            Qs_p = Gi @ Q_s @ Gi.T
            Qe_p = Gi @ Q_e @ Gi.T
            cs = M_INV_F @ np.array([Qs_p[0,0],Qs_p[1,1],Qs_p[2,2],Qs_p[0,1],Qs_p[0,2],Qs_p[1,2]])
            ce = M_INV_F @ np.array([Qe_p[0,0],Qe_p[1,1],Qe_p[2,2],Qe_p[0,1],Qe_p[0,2],Qe_p[1,2]])
            if np.all(ce >= -1e-9):
                if cone_of_g(cur) == vk:
                    ch = {k: Fraction(v) for k, v in chain.items() if v != 0}
                    if partial_W1(ch) == {vk: Fraction(1), V0_KEY: Fraction(-1)}:
                        return ch, verts
                ok = False; break
            best_t = 2.0; best_j = -1
            for j in range(6):
                if ce[j] < cs[j] - 1e-12:
                    th = cs[j] / (cs[j] - ce[j])
                    if th > t_cur - 1e-12 and th < best_t:
                        best_t = th; best_j = j
            if best_j == -1:
                ok = False; break
            img = tuple(canon_vec(mat_vec(cur, v)) for v in A3)
            facet = img[:best_j] + img[best_j+1:]
            cF = tuple(sorted(facet))
            inc = ((-1)**best_j) * perm_sign(facet, cF)
            chain[cF] += -inc
            cur = mat_mul(cur, WALL_STEPS[best_j])
            verts.append(cone_of_g(cur))
            t_cur = best_t
    raise RuntimeError(f"Fast path failed for {vk}")

_path_cache = {}
def get_path_and_verts(vk):
    if vk not in _path_cache:
        _path_cache[vk] = fast_path_v0_to_vk(vk)
    return _path_cache[vk]

def fill_0_cycle(z0):
    assert sum(z0.values()) == 0
    out = defaultdict(Fraction)
    for vk, coef in z0.items():
        if not coef or vk == V0_KEY: continue
        ch, _ = get_path_and_verts(vk)
        for ek, ev in ch.items():
            out[ek] += coef * ev
    out = {k: v for k, v in out.items() if v != 0}
    assert partial_W1(out) == {k: v for k, v in z0.items() if v != 0}
    return out

def solve_exact_sparse_mod_p(cols_list, rhs_dict, P=1000000007):
    """
    Solve A * x = b where columns of A are `cols_list[j] = [(row_key, int_val), ...]`,
    and `rhs_dict = {row_key: Fraction}`!
    Clear common denominator L of rhs_dict, solve mod P, wait: since A is totally unimodular-like
    (or small integer), we find a pivot basis of columns mod P, then solve EXACTLY over Q
    only on the tiny subset of pivot columns (or using sparse Gauss-Jordan over Fraction directly
    on ONLY the active pivot columns — 100% exact, zero rational reconstruction risk!)!
    """
    # Map row keys to 0..R-1
    row_keys = set(rhs_dict.keys())
    for col in cols_list:
        for rk, _ in col:
            row_keys.add(rk)
    row_list = sorted(row_keys)
    rmap = {rk: i for i, rk in enumerate(row_list)}
    nR = len(row_list); nC = len(cols_list)

    # Clear denominator of rhs
    L = 1
    for v in rhs_dict.values():
        L = math.lcm(L, v.denominator)
    b_mod = [0] * nR
    for rk, v in rhs_dict.items():
        b_mod[rmap[rk]] = ((v.numerator * (L // v.denominator)) % P)

    # Sparse Gaussian elimination mod P to select an independent set of columns whose span contains b!
    # Store rows as dicts {col: val} + augmented rhs in col = nC!
    # Better: process columns one by one (like sparse LU / pivot selection on rows!)
    # Actually: build row-basis of A^T? No, to find a subset of columns spanning b:
    # Maintain reduced row echelon form of ALREADY-CHOSEN columns (each pivot is a row index!).
    piv_row_to_col = {}  # piv_row -> (col_idx, dict {row: val} with val[piv_row] == 1)
    chosen_cols = []
    # Also track how to reduce b_mod against piv_row_to_col!
    b_rem = {i: v for i, v in enumerate(b_mod) if v != 0}

    def reduce_vec(vec):
        # Eliminate existing pivot rows from sparse vec {row: val mod P}
        v = dict(vec)
        # Keep eliminating while any key in v is a pivot row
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

    for j, col in enumerate(cols_list):
        if not b_rem:
            break  # Already in span!
        v = {rmap[rk]: val % P for rk, val in col if val % P != 0}
        v = reduce_vec(v)
        if not v:
            continue
        # Pick smallest-degree or first pivot row
        piv = next(iter(v))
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
        return None  # Not in span -> need more 2-cells!

    # Solve mod P directly by tracking `comb` mod P alongside `piv_row_to_col`!
    # Wait: redo sparse elimination ONLY on `chosen_cols` (fast, mod P, ~1 millisecond!)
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
        piv = next(iter(v))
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

    # Rational reconstruction from mod P (Euclidean algorithm -> exact small Fraction divided by L)!
    def rat_recon(a, m):
        a %= m
        if a == 0: return Fraction(0)
        # Check tiny signed int first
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

def fill_1_cycle_fast(z1):
    """Exact 1-cycle filler using local Voronoi hull + exact sparse linear algebra!"""
    assert partial_W1(z1) == {}
    if not z1:
        return {}
    # Collect all vertices of z1 and their Voronoi paths to V0_KEY!
    verts = set()
    for e in z1:
        for vk, _ in edge_bdy(e):
            verts.add(vk)
    hull = set(verts)
    for vk in list(verts):
        _, pv = get_path_and_verts(vk)
        hull.update(pv)

    # Expand hull by 0, 1, 2 BFS shells until partial_W2(faces_in_hull) spans z1!
    frontier = set(hull)
    faces_set = set()
    faces_list = []
    cols_list = []
    for shell in range(4):
        for vk in frontier:
            _, g, _ = canon_rep(6, vk)
            for f, fbdy in incident_faces_and_bdys_of_cone(g):
                if f not in faces_set:
                    faces_set.add(f)
                    faces_list.append(f)
                    cols_list.append(fbdy)
        t_s = time.time()
        sol = solve_exact_sparse_mod_p(cols_list, z1)
        if sol is not None:
            D = {faces_list[j]: val for j, val in sol.items()}
            assert partial_W2(D) == {k: v for k, v in z1.items() if v != 0}
            return D
        print(f"      shell={shell} hull={len(hull)} faces={len(faces_list)} solve={time.time()-t_s:.2f}s (need expand)", flush=True)
        # Expand frontier by 1 Voronoi neighbor shell
        nxt_front = set()
        for vk in frontier:
            _, g, _ = canon_rep(6, vk)
            for s in WALL_STEPS:
                v2 = cone_of_g(mat_mul(g, s))
                if v2 not in hull:
                    hull.add(v2); nxt_front.add(v2)
        frontier = nxt_front
    raise RuntimeError("Could not fill 1-cycle within 4 shells!")

def in_gamma1(g, N):
    return (g[0][0] % N == 1 % N) and (g[0][1] % N == 0) and (g[0][2] % N == 0)

def build_coset_reps(N):
    gens = []
    for i in range(3):
        for j in range(3):
            if i != j:
                for s in (1, -1):
                    M = [[1 if r == c else 0 for c in range(3)] for r in range(3)]
                    M[i][j] = s
                    gens.append(tuple(tuple(row) for row in M))
    reps = {(1 % N, 0, 0): I3}
    q = [I3]; head = 0
    while head < len(q):
        h = q[head]; head += 1
        for e in gens:
            h2 = mat_mul(h, e)
            row = (h2[0][0] % N, h2[0][1] % N, h2[0][2] % N)
            if row not in reps:
                reps[row] = h2; q.append(h2)
    return reps

def hecke_cosets_Up(p):
    return [((1,0,0),(a,p,0),(b,0,p)) for a in range(p) for b in range(p)]

def hecke_action_Up(gamma, idx, p, mats):
    M = mat_mul(gamma, mats[idx])
    inv_a = pow(M[0][0] % p, p - 2, p)
    ap = (M[1][0] * inv_a) % p
    bp = (M[2][0] * inv_a) % p
    rp = ap * p + bp
    gp = (
        M[0],
        tuple((M[1][j] - ap * M[0][j]) // p for j in range(3)),
        tuple((M[2][j] - bp * M[0][j]) // p for j in range(3)),
    )
    return rp, gp

def build_hecke_Up_data(p):
    ts = time.time()
    print(f"\n================ EXACT U_{p} ON H^2(Gamma_1'({p}), Q) ================", flush=True)
    coset_reps = build_coset_reps(p)
    mats_Up = hecke_cosets_Up(p)
    R = len(mats_Up)

    orbits_G, cell_to_orbit = {}, {}
    for k in [6, 5, 4, 3]:
        orb_list, row_map = [], {}
        for oi, (rep, stab) in enumerate(ORBITS[k]):
            stab_signs = [(s, 1 if k==6 else perm_sign(rep, tuple(canon_vec(mat_vec(s, v)) for v in rep))) for s in stab]
            visited = set()
            for row, h_row in sorted(coset_reps.items()):
                if row in visited: continue
                oidx = len(orb_list)
                stab_G = []
                for s, sgn_s in stab_signs:
                    hs = mat_mul(h_row, s)
                    row2 = (hs[0][0]%p, hs[0][1]%p, hs[0][2]%p)
                    visited.add(row2)
                    if (oi, row2) not in row_map:
                        row_map[(oi, row2)] = (oidx, s, sgn_s)
                    if row2 == row:
                        gs = mat_mul(hs, mat_inv_sl3(h_row))
                        stab_G.append((gs, sgn_s))
                cell_rep, sgn_rep = act_cell(k, h_row, rep)
                orb_list.append((oi, h_row, cell_rep, sgn_rep, stab_G))
        orbits_G[k] = orb_list
        cell_to_orbit[k] = row_map

    def decompose(k, cell):
        oi, g, _ = canon_rep(k, cell)
        row = (g[0][0]%p, g[0][1]%p, g[0][2]%p)
        oidx, s_stab, _ = cell_to_orbit[k][(oi, row)]
        _, h_orb, cell_orb, _, _ = orbits_G[k][oidx]
        gamma = mat_mul(g, mat_inv_sl3(mat_mul(h_orb, s_stab)))
        img, sgn = act_cell(k, gamma, cell_orb)
        assert img == cell
        return oidx, gamma, sgn

    def eval_tau(k, chain, tau_k):
        out = [defaultdict(Fraction) for _ in range(R)]
        for c, coef in chain.items():
            if not coef: continue
            oidx, gamma, sgn_a = decompose(k, c)
            for r in range(R):
                rp, gr = hecke_action_Up(gamma, r, p, mats_Up)
                for tv, tc in tau_k[oidx][r].items():
                    if not tc: continue
                    iv, si = act_cell(k, gr, tv)
                    out[rp][iv] += coef * sgn_a * tc * si
        return [{kk: vv for kk, vv in d.items() if vv != 0} for d in out]

    tau_0 = []
    for oidx, (_, _, cell_orb, _, stab_G) in enumerate(orbits_G[6]):
        avg = [defaultdict(Fraction) for _ in range(R)]
        m = len(stab_G)
        for s, _ in stab_G:
            for r in range(R):
                rp, sr = hecke_action_Up(s, r, p, mats_Up)
                avg[rp][cone_of_g(sr)] += Fraction(1, m)
        tau_0.append([{kk: vv for kk, vv in d.items() if vv != 0} for d in avg])

    tau_1 = []
    for oidx, (_, _, cell_orb, _, stab_G) in enumerate(orbits_G[5]):
        t0_b = eval_tau(6, partial_W1({cell_orb: Fraction(1)}), tau_0)
        raw_1 = [fill_0_cycle(t0_b[r]) for r in range(R)]
        avg = [defaultdict(Fraction) for _ in range(R)]
        m = len(stab_G)
        for s, _ in stab_G:
            _, sc = act_cell(5, s, cell_orb)
            for r in range(R):
                rp, sr = hecke_action_Up(s, r, p, mats_Up)
                for ek, ev in raw_1[r].items():
                    ei, se = act_cell(5, sr, ek)
                    avg[rp][ei] += Fraction(sc, m) * ev * se
        t1 = [{kk: vv for kk, vv in d.items() if vv != 0} for d in avg]
        for r in range(R): assert partial_W1(t1[r]) == t0_b[r]
        tau_1.append(t1)
    print(f"  tau_0 & tau_1 built in {time.time()-ts:.2f}s!", flush=True)

    tau_2 = []
    for oidx, (_, _, cell_orb, _, stab_G) in enumerate(orbits_G[4]):
        t1_b = eval_tau(5, partial_W2({cell_orb: Fraction(1)}), tau_1)
        raw_2 = [fill_1_cycle_fast(t1_b[r]) for r in range(R)]
        avg = [defaultdict(Fraction) for _ in range(R)]
        m = len(stab_G)
        for s, _ in stab_G:
            _, sc = act_cell(4, s, cell_orb)
            for r in range(R):
                rp, sr = hecke_action_Up(s, r, p, mats_Up)
                for fk, fv in raw_2[r].items():
                    fi, sf = act_cell(4, sr, fk)
                    avg[rp][fi] += Fraction(sc, m) * fv * sf
        t2 = [{kk: vv for kk, vv in d.items() if vv != 0} for d in avg]
        for r in range(R): assert partial_W2(t2[r]) == t1_b[r]
        tau_2.append(t2)
    print(f"  EXACT tau_2 built in {time.time()-ts:.2f}s! ({len(orbits_G[4])} orbits x {R} cosets)", flush=True)

    # Check denominators in tau_2!
    denoms = set()
    for t2_o in tau_2:
        for d in t2_o:
            for v in d.values():
                denoms.add(v.denominator)
    print(f"  tau_2 coefficient denominators: {sorted(denoms)[:20]} (max={max(denoms) if denoms else 1})")

    # Compute U_p on H^2(Gamma_1'(p), Q)!
    surv = {k: [oi for oi, (_, _, c, _, sg) in enumerate(orbits_G[k]) if all(act_cell(k, s, c)[1]==1 for s,_ in sg)] for k in [6,5,4,3]}
    imap = {k: {oi: i for i, oi in enumerate(surv[k])} for k in [6,5,4,3]}

    D1 = sp.zeros(len(surv[4]), len(surv[5]))
    for row, oi_f in enumerate(surv[4]):
        for ek, ev in partial_W2({orbits_G[4][oi_f][2]: Fraction(1)}).items():
            oi_e, _, se = decompose(5, ek)
            if oi_e in imap[5]:
                D1[row, imap[5][oi_e]] += sp.Rational(ev.numerator, ev.denominator) * se

    D2 = sp.zeros(len(surv[3]), len(surv[4]))
    for row, oi_t in enumerate(surv[3]):
        for fk, fv in partial_W3_single(orbits_G[3][oi_t][2]).items():
            oi_f, _, sf = decompose(4, fk)
            if oi_f in imap[4]:
                D2[row, imap[4][oi_f]] += sp.Rational(fv.numerator, fv.denominator) * sf
    assert (D2 * D1).is_zero_matrix, "D2 * D1 != 0!"

    n2 = len(surv[4])
    U_sp = sp.zeros(n2, n2)
    for row, oi_f in enumerate(surv[4]):
        for r in range(R):
            for fk, fv in tau_2[oi_f][r].items():
                oi_t, _, st = decompose(4, fk)
                if oi_t in imap[4]:
                    U_sp[row, imap[4][oi_t]] += sp.Rational(fv.numerator, fv.denominator) * st

    ker_D2 = D2.nullspace()
    im_D1 = D1.columnspace()
    for v in ker_D2:
        assert (D2 * (U_sp * v)).is_zero_matrix, "U_p failed ker(D2)!"
    B_cols = list(im_D1)
    h2_reps = []
    for v in ker_D2:
        if sp.Matrix.hstack(*(B_cols + [v])).rank() > len(B_cols):
            B_cols.append(v); h2_reps.append(v)
    B_mat = sp.Matrix.hstack(*B_cols)
    d_im, d_h2 = len(im_D1), len(h2_reps)
    for v in im_D1:
        sol = B_mat.gauss_jordan_solve(U_sp * v)[0]
        assert B_mat * sol == U_sp * v and all(sol[i] == 0 for i in range(d_im, len(B_cols)))

    U_H2 = sp.zeros(d_h2, d_h2)
    for j, v in enumerate(h2_reps):
        sol = B_mat.gauss_jordan_solve(U_sp * v)[0]
        assert B_mat * sol == U_sp * v
        for i in range(d_h2): U_H2[i, j] = sol[d_im + i]

    print(f"  dim H^2(Gamma_1'({p}), Q) = {d_h2}")
    print(f"  EXACT U_{p} matrix on H^2:\n{U_H2}")
    print(f"  charpoly(U_{p}) = {sp.factor(U_H2.charpoly().as_expr())}")
    print(f"  eigenvals(U_{p}) = {U_H2.eigenvals()}")
    return orbits_G, tau_2, U_sp, D1, D2, surv, imap, decompose, mats_Up, h2_reps, U_H2

if __name__ == "__main__":
    build_hecke_Up_data(3)
