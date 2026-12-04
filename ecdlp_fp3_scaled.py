#!/usr/bin/env python3
"""Scaled end-to-end ECDLP solver on prime-order non-subfield E(F_{p^3}): y^2 = x^3 + b
combining:
  1. In-process libmsolve_inproc.so (zero subprocess/tempfile overhead)
  2. Multi-process parallel relation collection across CPU cores
  3. GLV 3x endomorphism folding (beta in F_p^*)
  4. Double Large Prime (2-LP) graph merging (shrinking matrix size from B_x/3 to M ~ (B_x/3)^(2/3))
  5. Exact mod-n linear algebra + target extraction of unknown secret scalar k (Q = k*G)
"""
import ctypes
import json
import multiprocessing as mp
import os
from pathlib import Path
import random
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
LIB_PATH = ROOT / 'libmsolve_inproc.so'
sys.path.insert(0, str(ROOT / '.pylibs'))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

from flint import nmod_poly

from weil_descent_experiment import (
    ExtField,
    poly_scale,
    ext_sym_add,
    ext_sym_sub,
    ext_sym_scale_const,
    ext_sym_mul,
    ext_const_sym,
)
from weil_n3_n4_benchmark import NonSubfieldCurve
from ecdlp_fp3_demo import scalar_mul, solve_linear_mod_n
from sympy import isprime
from weil_descent_experiment import find_irreducible
import math


def j0_six_orders(p, n_ext=3):
    """Exact 6 possible group orders for y^2 = x^3 + b over F_{p^n} (p = 1 mod 3)
    via Cornacchia's representation p = a^2 + 3*b^2 -> q = A^2 + 3*B^2.
    """
    # Find a, b with a^2 + 3*b^2 = p (trivial search for small p, or Cornacchia)
    a0 = b0 = None
    for b in range(1, math.isqrt(p // 3) + 2):
        rem = p - 3 * b * b
        if rem > 0:
            a = math.isqrt(rem)
            if a * a == rem:
                a0, b0 = a, b
                break
    assert a0 is not None
    # Raise (a0 + b0*sqrt(-3))^n_ext to get (A + B*sqrt(-3)) with A^2 + 3*B^2 = p^n_ext
    A, B = 1, 0
    for _ in range(n_ext):
        A, B = A * a0 - 3 * B * b0, A * b0 + B * a0
    q = p ** n_ext
    assert A * A + 3 * B * B == q
    cands = sorted({
        q + 1 - 2 * A, q + 1 + 2 * A,
        q + 1 - A - 3 * B, q + 1 - A + 3 * B,
        q + 1 + A - 3 * B, q + 1 + A + 3 * B,
    })
    return cands


def find_prime_order_curve_fast(p):
    """Find a non-subfield prime-order curve y^2 = x^3 + b over F_{p^3} in milliseconds."""
    assert p % 3 == 1
    mod_coeffs = find_irreducible(p, 3)
    F = ExtField(p, mod_coeffs)
    prime_cands = [n for n in j0_six_orders(p, 3) if isprime(n)]
    assert prime_cands, f'No prime twist order for p={p}'
    rng = random.Random(123456 + p)
    for c0 in range(p):
        for c1 in range(1, p):
            b_ext = [c0, c1, 0]
            curve = NonSubfieldCurve(F, b_ext)
            P = None
            for _ in range(30):
                rx = [rng.randrange(p) for _ in range(3)]
                ry = F.sqrt(F.add(F.mul(F.mul(rx, rx), rx), b_ext))
                if ry is not None and not F.is_zero(ry):
                    P = (rx, ry)
                    break
            if P is None:
                continue
            for n in prime_cands:
                if scalar_mul(curve, n, P) is None:
                    return F, curve, b_ext, n, P
    raise RuntimeError(f'No prime-order curve found for p={p}')


# Worker globals (initialized once per worker process)
_W_LIB = None
_W_F = None
_W_CURVE = None
_W_N = None
_W_G = None
_W_VIDX = {'u0': 0, 'u1': 1, 'u2': 2, 'v0': 3, 'v1': 4, 'v2': 5}


def _init_worker(p, mod_coeffs, b_ext, n, G):
    global _W_LIB, _W_F, _W_CURVE, _W_N, _W_G
    _W_LIB = ctypes.CDLL(str(LIB_PATH))
    _W_LIB.solve_ff_inproc.argtypes = [
        ctypes.c_uint32, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_int64),
    ]
    _W_LIB.solve_ff_inproc.restype = ctypes.c_int
    _W_F = ExtField(p, mod_coeffs)
    _W_CURVE = NonSubfieldCurve(_W_F, b_ext)
    _W_N = n
    _W_G = G


def _decompose_inproc(F, curve, lib, target, out_buf):
    p = F.p
    r, yR = target
    a1 = [{('u0',): 1}, {('u1',): 1}, {('u2',): 1}]
    b0 = [{('v0',): 1}, {('v1',): 1}, {('v2',): 1}]
    r2 = F.mul(r, r)
    a0 = ext_sym_sub(
        F,
        ext_sym_sub(F, ext_sym_scale_const(F, b0, yR), ext_const_sym(r2)),
        ext_sym_scale_const(F, a1, r),
    )
    b0_sq = ext_sym_mul(F, b0, b0)
    a1_sq = ext_sym_mul(F, a1, a1)
    n3 = ext_sym_sub(F, [poly_scale(c, 2, p) for c in a1], b0_sq)
    n2 = ext_sym_add(F, a1_sq, [poly_scale(c, 2, p) for c in a0])
    n1 = [poly_scale(c, 2, p) for c in ext_sym_mul(F, a1, a0)]
    c2 = ext_sym_add(F, n3, ext_const_sym(r))
    c1 = ext_sym_add(F, n2, ext_sym_scale_const(F, c2, r))
    c0 = ext_sym_add(F, n1, ext_sym_scale_const(F, c1, r))
    eqs = [c2[1], c2[2], c1[1], c1[2], c0[1], c0[2]]

    lens_py = []
    exps_py = []
    cfs_py = []
    for eq in eqs:
        lens_py.append(len(eq))
        for key, coeff in eq.items():
            row = [0, 0, 0, 0, 0, 0]
            for vn in key:
                row[_W_VIDX[vn]] += 1
            exps_py.extend(row)
            cfs_py.append(coeff % p)

    lens_c = (ctypes.c_int32 * len(lens_py))(*lens_py)
    exps_c = (ctypes.c_int32 * len(exps_py))(*exps_py)
    cfs_c = (ctypes.c_int32 * len(cfs_py))(*cfs_py)
    nsols = lib.solve_ff_inproc(p, 6, 6, lens_c, exps_c, cfs_c, 1, 64, out_buf)

    for si in range(max(0, nsols)):
        sol = [int(out_buf[si * 6 + j]) for j in range(6)]
        a1_v, b0_v = sol[:3], sol[3:]
        if F.is_zero(b0_v):
            continue
        a0_v = F.sub(F.sub(F.mul(yR, b0_v), r2), F.mul(a1_v, r))
        c2_v = F.add(F.sub(F.scale(a1_v, 2), F.mul(b0_v, b0_v)), r)
        c1_v = F.add(F.add(F.mul(a1_v, a1_v), F.scale(a0_v, 2)), F.mul(r, c2_v))
        c0_v = F.add(F.scale(F.mul(a1_v, a0_v), 2), F.mul(r, c1_v))
        if c2_v[1:] != [0, 0] or c1_v[1:] != [0, 0] or c0_v[1:] != [0, 0]:
            continue
        cc = [c0_v[0], c1_v[0], c2_v[0], 1]
        rts = nmod_poly(cc, p).roots()
        if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
            continue
        b0_inv = F.inv(b0_v)
        pts = []
        ok = True
        for rt, _ in rts:
            xf = int(rt)
            ax = F.add(F.add(F.from_fp((xf * xf) % p), F.scale(a1_v, xf)), a0_v)
            P = (F.from_fp(xf), F.mul(F.neg(ax), b0_inv))
            if not curve.on_curve(P):
                ok = False
                break
            pts.append((xf, P[1]))
        if ok and curve.sum_points([(F.from_fp(xf), yv) for xf, yv in pts]) == target:
            return pts
    return None


def _worker_batch(args):
    seed, batch_size = args
    rng = random.Random(seed)
    out_buf = (ctypes.c_int64 * (64 * 6))()
    found = []
    for _ in range(batch_size):
        alpha = rng.randrange(2, _W_N - 1)
        R = scalar_mul(_W_CURVE, alpha, _W_G)
        if R is None:
            continue
        pts = _decompose_inproc(_W_F, _W_CURVE, _W_LIB, R, out_buf)
        if pts is not None:
            found.append((alpha, pts))
    return batch_size, found


class TwoLPGraph:
    """Double Large Prime (2-LP) forest/cycle merger modulo prime n.

    Each relation is stored as (small_vec: dict[int, int], rhs: int) representing
      sum_{i in S} small_vec[i] * l_i = rhs (mod n).
    For large primes u >= M, we maintain a rooted forest where each node u stores
      l_u = (coeff * l_{parent[u]} + small_vec + rhs) (mod n)
    (with parent = -1 meaning u is eliminated purely in terms of S!).
    """
    def __init__(self, M, mod_n):
        self.M = M
        self.n = mod_n
        # parent[u] = (parent_id, coeff_on_parent, small_vec, const_rhs)
        # representing: l_u = coeff_on_parent * l_{parent_id} + sum small_vec[i]*l_i + const_rhs (mod n)
        # If parent_id == -1, coeff_on_parent == 0 (u is fully expressed over S!).
        self.parent = {}
        self.full_relations = []

    def _vec_add(self, a, b, scale=1):
        n = self.n
        out = dict(a)
        for k, v in b.items():
            nv = (out.get(k, 0) + scale * v) % n
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def _vec_scale(self, a, s):
        n = self.n
        s %= n
        if not s:
            return {}
        return {k: (v * s) % n for k, v in a.items() if (v * s) % n}

    def express(self, u):
        """Return (root_id, coeff, small_vec, const_rhs) with l_u = coeff*l_root + small_vec + const_rhs."""
        if u not in self.parent:
            return u, 1, {}, 0
        # Walk to root (with path compression)
        pid, c, sv, rhs = self.parent[u]
        if pid == -1:
            return -1, 0, sv, rhs
        r, rc, rsv, rrhs = self.express(pid)
        new_c = (c * rc) % self.n
        new_sv = self._vec_add(sv, rsv, scale=c)
        new_rhs = (rhs + c * rrhs) % self.n
        self.parent[u] = (r, new_c, new_sv, new_rhs)
        return r, new_c, new_sv, new_rhs

    def add_relation(self, sparse_vec, rhs):
        """Process a relation sum sparse_vec[o]*l_o = rhs (mod n).
        Returns True if a new full relation over S (0..M-1) was emitted.
        """
        n = self.n
        small = {}
        large = {}
        for o, c in sparse_vec.items():
            c %= n
            if not c:
                continue
            if o < self.M:
                small[o] = (small.get(o, 0) + c) % n
            else:
                large[o] = (large.get(o, 0) + c) % n

        # Clean zeros
        small = {k: v for k, v in small.items() if v}
        large = {k: v for k, v in large.items() if v}
        if len(large) > 2:
            return False  # discard 3-LP relations

        # Substitute current forest expressions for all large primes
        rem_large = {}
        cur_rhs = rhs % n
        for u, cu in large.items():
            r, rc, rsv, rrhs = self.express(u)
            # cu * l_u = cu*rc*l_r + cu*rsv + cu*rrhs
            small = self._vec_add(small, rsv, scale=cu)
            cur_rhs = (cur_rhs - cu * rrhs) % n
            if r != -1 and (cu * rc) % n != 0:
                rem_large[r] = (rem_large.get(r, 0) + cu * rc) % n
        rem_large = {k: v for k, v in rem_large.items() if v}

        if len(rem_large) == 0:
            if small:
                self.full_relations.append((small, cur_rhs))
                return True
            return False
        elif len(rem_large) == 1:
            # cu * l_r + small = cur_rhs => l_r = -cu^-1 * small + cu^-1 * cur_rhs
            (r, cu), = rem_large.items()
            inv = pow(cu, -1, n)
            self.parent[r] = (-1, 0, self._vec_scale(small, (-inv) % n), (cur_rhs * inv) % n)
            return False
        else:
            # len(rem_large) == 2: cu*l_u + cv*l_v + small = cur_rhs
            (u, cu), (v, cv) = list(rem_large.items())
            # Express u in terms of v: l_u = (-cv/cu)*l_v + (-1/cu)*small + cur_rhs/cu
            inv = pow(cu, -1, n)
            self.parent[u] = (
                v,
                (-cv * inv) % n,
                self._vec_scale(small, (-inv) % n),
                (cur_rhs * inv) % n,
            )
            return False

    def resolve_log(self, u, small_logs):
        """Given solved logs for S (0..M-1), compute l_u if u is rooted in S."""
        if u < self.M:
            return small_logs[u]
        r, rc, sv, rhs = self.express(u)
        if r != -1:
            return None
        val = rhs
        for k, c in sv.items():
            val = (val + c * small_logs[k]) % self.n
        return val


def run_scaled_ecdlp(p, n_workers=12):
    t_curve0 = perf_counter()
    F, curve, b_ext, n, G = find_prime_order_curve_fast(p)
    t_curve = perf_counter() - t_curve0
    print(f'  [p={p}] found prime-order curve n={n} ({n.bit_length()}-bit) in {t_curve*1000:.1f}ms', flush=True)

    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1:
            break
    phi_G = (F.scale(G[0], beta), G[1])
    lam = None
    for cand in range(2, 100):
        c = pow(cand, (n - 1) // 3, n)
        if c != 1:
            for root in (c, (c * c) % n):
                if scalar_mul(curve, root, G) == phi_G:
                    lam = root
                    break
            if lam is not None:
                break
    assert lam is not None

    # Build GLV-folded factor base
    t_fb0 = perf_counter()
    x_to_orbit = {}
    orbit_reps = []
    for x in range(p):
        if x in x_to_orbit:
            continue
        xe = F.from_fp(x)
        y = F.sqrt(F.add(F.mul(F.mul(xe, xe), xe), b_ext))
        if y is None:
            continue
        ny = F.neg(y)
        canon_y = y if tuple(y) <= tuple(ny) else ny
        oid = len(orbit_reps)
        orbit_reps.append((x, canon_y))
        for e in range(3):
            xe_fp = (pow(beta, e, p) * x) % p
            if xe_fp not in x_to_orbit:
                x_to_orbit[xe_fp] = (oid, e, canon_y)
    n_orbits = len(orbit_reps)
    M = max(12, int(round(n_orbits ** (2.0 / 3.0))))
    t_fb = perf_counter() - t_fb0

    rng = random.Random(20261205 + p * 29)
    secret_k = rng.randrange(2, n - 1)
    Q = scalar_mul(curve, secret_k, G)

    # Parallel in-process libmsolve relation collection + 2-LP merging!
    t_rel0 = perf_counter()
    graph = TwoLPGraph(M, n)
    total_calls = 0
    total_raw_rels = 0
    batch_size = 40
    batch_idx = 0
    ctx = mp.get_context('spawn')

    with ctx.Pool(
        processes=n_workers,
        initializer=_init_worker,
        initargs=(p, F.mod, b_ext, n, G),
    ) as pool:
        small_logs = None
        target_full = M + 20
        while small_logs is None:
            while len(graph.full_relations) < target_full:
                jobs = [(20261205 + p * 1000 + batch_idx * n_workers + w, batch_size) for w in range(n_workers)]
                batch_idx += 1
                for n_called, batch_found in pool.map(_worker_batch, jobs):
                    total_calls += n_called
                    total_raw_rels += len(batch_found)
                    for alpha, pts in batch_found:
                        sparse = {}
                        for xf, yv in pts:
                            oid, e, canon_y = x_to_orbit[xf]
                            sign = 1 if yv == canon_y else -1
                            coeff = (sign * pow(lam, e, n)) % n
                            sparse[oid] = (sparse.get(oid, 0) + coeff) % n
                        graph.add_relation(sparse, alpha)
            t_la0 = perf_counter()
            rows = [sv for sv, _ in graph.full_relations]
            rhs_list = [rv for _, rv in graph.full_relations]
            small_logs = solve_linear_mod_n(rows, rhs_list, M, n)
            t_la = perf_counter() - t_la0
            if small_logs is None:
                target_full = len(graph.full_relations) + max(20, M // 4)
    t_rel = (perf_counter() - t_rel0) - t_la

    # Count how many total orbits are now resolved (S + rooted large primes)!
    resolved_orbits = sum(1 for u in range(n_orbits) if graph.resolve_log(u, small_logs) is not None)

    # Phase 3: Target decomposition Q + gamma*G = P1 + P2 + P3 using in-process libmsolve!
    t_tgt0 = perf_counter()
    lib = ctypes.CDLL(str(LIB_PATH))
    lib.solve_ff_inproc.argtypes = [
        ctypes.c_uint32, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_int64),
    ]
    lib.solve_ff_inproc.restype = ctypes.c_int
    out_buf = (ctypes.c_int64 * (64 * 6))()

    tgt_calls = 0
    recovered_k = None
    while recovered_k is None:
        gamma = rng.randrange(1, n - 1)
        R = curve.add(Q, scalar_mul(curve, gamma, G))
        if R is None:
            continue
        tgt_calls += 1
        pts = _decompose_inproc(F, curve, lib, R, out_buf)
        if pts is None:
            continue
        total_log = 0
        ok = True
        for xf, yv in pts:
            oid, e, canon_y = x_to_orbit[xf]
            olog = graph.resolve_log(oid, small_logs)
            if olog is None:
                ok = False
                break
            sign = 1 if yv == canon_y else -1
            coeff = (sign * pow(lam, e, n)) % n
            total_log = (total_log + coeff * olog) % n
        if ok:
            recovered_k = (total_log - gamma) % n
    t_tgt = perf_counter() - t_tgt0

    assert recovered_k == secret_k
    assert scalar_mul(curve, recovered_k, G) == Q

    return {
        'p': p,
        'b_ext': b_ext,
        'prime_order_n': n,
        'q_bits': n.bit_length(),
        'lifting_x': len(x_to_orbit),
        'glv_orbits': n_orbits,
        'matrix_size_M': M,
        'resolved_orbits': resolved_orbits,
        'workers': n_workers,
        'total_msolve_calls': total_calls,
        'calls_per_sec': total_calls / t_rel,
        'raw_relations': total_raw_rels,
        'full_2lp_relations': len(graph.full_relations),
        'target_calls': tgt_calls,
        'secret_k': secret_k,
        'recovered_k': recovered_k,
        'match': recovered_k == secret_k,
        'curve_find_s': t_curve,
        'fb_build_s': t_fb,
        'relation_collect_s': t_rel,
        'linear_algebra_s': t_la,
        'target_extract_s': t_tgt,
        'total_attack_s': t_fb + t_rel + t_la + t_tgt,
    }


def main():
    out = []
    for p in (307, 1051):
        res = run_scaled_ecdlp(p, n_workers=12)
        out.append(res)
        print(
            f"p={res['p']:4d} (~{res['q_bits']}-bit prime n={res['prime_order_n']}) | "
            f"orbits={res['glv_orbits']} -> 2-LP matrix M={res['matrix_size_M']} (resolved {res['resolved_orbits']}/{res['glv_orbits']}) | "
            f"calls={res['total_msolve_calls']} ({res['calls_per_sec']:.0f}/s on {res['workers']} cores) "
            f"raw_rels={res['raw_relations']} -> full_S={res['full_2lp_relations']} | "
            f"collect={res['relation_collect_s']:.2f}s LA={res['linear_algebra_s']*1000:.2f}ms "
            f"target={res['target_extract_s']*1000:.1f}ms ({res['target_calls']} calls) | "
            f"RECOVERED k={res['recovered_k']} == secret_k ({res['match']})",
            flush=True,
        )
    dest = ROOT / 'ecdlp_fp3_scaled_results.json'
    dest.write_text(json.dumps(out, indent=2) + '\n')
    print(f'Saved {dest}', flush=True)


if __name__ == '__main__':
    main()
