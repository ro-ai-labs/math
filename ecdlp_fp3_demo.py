#!/usr/bin/env python3
"""End-to-end private scalar recovery (Q = k*G) on prime-order non-subfield
curves E(F_{p^3}): y^2 = x^3 + b (b in F_{p^3} \\ F_p, p = 1 mod 3) using:
  1. Conic L(4O) 6x6 quadratic Weil descent via msolve (F4 + FGLM)
  2. GLV 3x endomorphism folding (beta in F_p^*) on {x in F_p}
  3. Exact mod-n linear algebra to recover all factor-base orbit logs
  4. Target decomposition Q + gamma*G = P1 + P2 + P3 to extract secret k
"""
import json
import math
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parent
MSOLVE_BIN = ROOT / '.mamba_solvers/bin/msolve'
sys.path.insert(0, str(ROOT / '.pylibs'))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

from flint import nmod_poly
from sympy import isprime

from weil_descent_experiment import (
    ExtField,
    find_irreducible,
    poly_scale,
    fmt_mon_poly,
    ext_sym_add,
    ext_sym_sub,
    ext_sym_scale_const,
    ext_sym_mul,
    ext_const_sym,
    parse_msolve_rur,
)
from weil_n3_n4_benchmark import NonSubfieldCurve


def scalar_mul(curve: NonSubfieldCurve, k: int, P):
    acc = None
    base = P
    while k > 0:
        if k & 1:
            acc = curve.add(acc, base)
        k >>= 1
        if k:
            base = curve.add(base, base)
    return acc


def pt_key(P):
    return None if P is None else (tuple(P[0]), tuple(P[1]))


def find_point_order_bsgs(curve: NonSubfieldCurve, P):
    """Find exact order of P in E(F_q) using Hasse-interval BSGS."""
    q = curve.F.p ** curve.F.n
    lo = q + 1 - int(2 * math.isqrt(q)) - 2
    hi = q + 1 + int(2 * math.isqrt(q)) + 2
    span = hi - lo + 1
    m = math.isqrt(span) + 1

    # Baby steps: j*P for j in 0..m-1
    table = {}
    cur = None
    for j in range(m):
        k = pt_key(cur)
        if k not in table:
            table[k] = j
        cur = curve.add(cur, P)

    # Giant steps: (lo + i*m)*P
    step = scalar_mul(curve, m, P)
    neg_step = curve.neg(step)
    giant = scalar_mul(curve, lo, P)
    cand_order = None
    for i in range(m + 2):
        # We want (lo + i*m)*P == -j*P => (lo + i*m + j)*P = O
        neg_g = pt_key(curve.neg(giant))
        if neg_g in table:
            order = lo + i * m + table[neg_g]
            if order > 0 and scalar_mul(curve, order, P) is None:
                cand_order = order
                break
        giant = curve.add(giant, step)
    assert cand_order is not None, 'BSGS failed to find order in Hasse interval'
    return cand_order


def find_prime_order_curve(p):
    """Find a non-subfield curve y^2 = x^3 + b over F_{p^3} with prime order n."""
    assert p % 3 == 1
    mod_coeffs = find_irreducible(p, 3)
    F = ExtField(p, mod_coeffs)
    rng = random.Random(123456 + p)

    for c0 in range(p):
        for c1 in range(1, p):
            b_ext = [c0, c1, 0]
            curve = NonSubfieldCurve(F, b_ext)
            # Sample a random point P
            P = None
            for _ in range(50):
                rx = [rng.randrange(p) for _ in range(3)]
                rhs = F.add(F.mul(F.mul(rx, rx), rx), b_ext)
                ry = F.sqrt(rhs)
                if ry is not None and not F.is_zero(ry):
                    P = (rx, ry)
                    break
            if P is None:
                continue
            order = find_point_order_bsgs(curve, P)
            if isprime(order):
                return F, curve, b_ext, order, P
    raise RuntimeError(f'No prime-order curve found for p={p}')


def decompose_target_conic(F: ExtField, curve: NonSubfieldCurve, target):
    """Run conic L(4O) 6x6 quadratic Weil descent via msolve to decompose target."""
    p = F.p
    r, yR = target
    vnames = ['u0', 'u1', 'u2', 'v0', 'v1', 'v2']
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
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_mon_poly(eq) for eq in eqs) + '\n'

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        subprocess.run(
            [str(MSOLVE_BIN), '-t', '1', '-f', str(inp), '-o', str(out)],
            capture_output=True, text=True, timeout=10.0, check=True,
        )
        txt = out.read_text()

    _, sols = parse_msolve_rur(txt, p)
    for sol in sols:
        a1_v, b0_v = sol[:3], sol[3:]
        if F.is_zero(b0_v):
            continue
        a0_v = F.sub(F.sub(F.mul(yR, b0_v), r2), F.mul(a1_v, r))
        n3_v = F.sub(F.scale(a1_v, 2), F.mul(b0_v, b0_v))
        n2_v = F.add(F.mul(a1_v, a1_v), F.scale(a0_v, 2))
        n1_v = F.scale(F.mul(a1_v, a0_v), 2)
        c2_v = F.add(n3_v, r)
        c1_v = F.add(n2_v, F.mul(r, c2_v))
        c0_v = F.add(n1_v, F.mul(r, c1_v))
        if c2_v[1:] != [0, 0] or c1_v[1:] != [0, 0] or c0_v[1:] != [0, 0]:
            continue
        cc_fp = [c0_v[0], c1_v[0], c2_v[0], 1]
        rts = nmod_poly(cc_fp, p).roots()
        if len(rts) != 3 or any(int(m) != 1 for _, m in rts):
            continue
        b0_inv = F.inv(b0_v)
        rec = []
        ok = True
        for rt, _ in rts:
            x_fp = int(rt)
            x_ext = F.from_fp(x_fp)
            ax = F.add(F.add(F.from_fp((x_fp * x_fp) % p), F.scale(a1_v, x_fp)), a0_v)
            y_ext = F.mul(F.neg(ax), b0_inv)
            P = (x_ext, y_ext)
            if not curve.on_curve(P):
                ok = False
                break
            rec.append((x_fp, P))
        if ok and curve.sum_points([pt for _, pt in rec]) == target:
            return rec
    return None


def solve_linear_mod_n(rows, rhs, n_vars, mod_n):
    """Exact Gaussian elimination mod prime mod_n on an overdetermined m x n_vars system."""
    m = len(rows)
    aug = [[0] * (n_vars + 1) for _ in range(m)]
    for r_idx, (sparse_row, b_val) in enumerate(zip(rows, rhs)):
        for col, coeff in sparse_row.items():
            aug[r_idx][col] = coeff % mod_n
        aug[r_idx][n_vars] = b_val % mod_n

    pivot_row = 0
    for col in range(n_vars):
        found = None
        for r in range(pivot_row, m):
            if aug[r][col] != 0:
                found = r
                break
        if found is None:
            return None  # rank deficient
        aug[pivot_row], aug[found] = aug[found], aug[pivot_row]
        inv = pow(aug[pivot_row][col], -1, mod_n)
        prow = aug[pivot_row]
        for c in range(col, n_vars + 1):
            prow[c] = (prow[c] * inv) % mod_n
        for r in range(m):
            if r != pivot_row and aug[r][col] != 0:
                fac = aug[r][col]
                rrow = aug[r]
                for c in range(col, n_vars + 1):
                    rrow[c] = (rrow[c] - fac * prow[c]) % mod_n
        pivot_row += 1

    # Verify consistency of extra rows
    for r in range(n_vars, m):
        assert aug[r][n_vars] == 0, 'Inconsistent relation system!'
    return [aug[i][n_vars] % mod_n for i in range(n_vars)]


def run_ecdlp_demo(p):
    t_all = perf_counter()
    F, curve, b_ext, n, G = find_prime_order_curve(p)
    t_curve = perf_counter() - t_all

    # Find primitive cube root of unity beta in F_p and corresponding GLV eigenvalue lam mod n
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1:
            break
    phi_G = (F.scale(G[0], beta), G[1])
    assert curve.on_curve(phi_G)
    # Find lam mod n with lam^2 + lam + 1 = 0 mod n and lam*G == phi_G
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

    # Build GLV-folded factor base over {x in F_p}
    # Map every lifting x in F_p to (orbit_id, glv_power in {0,1,2}, canonical_y)
    # Note x = 0 has orbit size 1 (fixed by beta), while x != 0 has orbit size 3.
    t_fb0 = perf_counter()
    x_to_orbit = {}
    orbit_reps = []
    for x in range(p):
        if x in x_to_orbit:
            continue
        x_ext = F.from_fp(x)
        rhs = F.add(F.mul(F.mul(x_ext, x_ext), x_ext), b_ext)
        y_ext = F.sqrt(rhs)
        if y_ext is None:
            continue
        # Canonical y: smaller tuple between y_ext and -y_ext
        neg_y = F.neg(y_ext)
        canon_y = y_ext if tuple(y_ext) <= tuple(neg_y) else neg_y
        oid = len(orbit_reps)
        orbit_reps.append((x, canon_y))
        # Orbit: beta^e * x has the SAME y^2 = (beta^e x)^3 + b = x^3 + b!
        for e in range(3):
            xe = (pow(beta, e, p) * x) % p
            if xe not in x_to_orbit:
                x_to_orbit[xe] = (oid, e, canon_y)
    n_orbits = len(orbit_reps)
    n_lifting_x = len(x_to_orbit)
    t_fb = perf_counter() - t_fb0

    # Secret scalar k (chosen randomly, unknown to the solver!)
    rng = random.Random(20261205 + p * 13)
    secret_k = rng.randrange(2, n - 1)
    Q = scalar_mul(curve, secret_k, G)

    # Phase 1: Collect GLV-folded relations alpha_j * G = P1 + P2 + P3
    t_rel0 = perf_counter()
    rows = []
    rhs_list = []
    calls = 0
    seen_alphas = set()
    target_relations = n_orbits + 12
    while len(rows) < target_relations:
        alpha = rng.randrange(2, n - 1)
        if alpha in seen_alphas:
            continue
        seen_alphas.add(alpha)
        R = scalar_mul(curve, alpha, G)
        if R is None:
            continue
        calls += 1
        rec = decompose_target_conic(F, curve, R)
        if rec is None:
            continue
        sparse = {}
        for x_fp, (_, y_ext) in rec:
            oid, e, canon_y = x_to_orbit[x_fp]
            sign = 1 if y_ext == canon_y else -1
            coeff = (sign * pow(lam, e, n)) % n
            sparse[oid] = (sparse.get(oid, 0) + coeff) % n
        rows.append(sparse)
        rhs_list.append(alpha)
    t_rel = perf_counter() - t_rel0

    # Phase 2: Exact linear algebra mod n to recover all orbit discrete logs
    t_la0 = perf_counter()
    orbit_logs = solve_linear_mod_n(rows, rhs_list, n_orbits, n)
    # If rank-deficient (rare), collect a few more relations
    while orbit_logs is None:
        for _ in range(10):
            alpha = rng.randrange(2, n - 1)
            if alpha in seen_alphas:
                continue
            seen_alphas.add(alpha)
            R = scalar_mul(curve, alpha, G)
            calls += 1
            rec = decompose_target_conic(F, curve, R)
            if rec is None:
                continue
            sparse = {}
            for x_fp, (_, y_ext) in rec:
                oid, e, canon_y = x_to_orbit[x_fp]
                sign = 1 if y_ext == canon_y else -1
                coeff = (sign * pow(lam, e, n)) % n
                sparse[oid] = (sparse.get(oid, 0) + coeff) % n
            rows.append(sparse)
            rhs_list.append(alpha)
        orbit_logs = solve_linear_mod_n(rows, rhs_list, n_orbits, n)
    t_la = perf_counter() - t_la0

    # Phase 3: Target decomposition Q + gamma*G = P1 + P2 + P3 => recover secret_k!
    t_tgt0 = perf_counter()
    tgt_calls = 0
    recovered_k = None
    while recovered_k is None:
        gamma = rng.randrange(1, n - 1)
        R = curve.add(Q, scalar_mul(curve, gamma, G))
        if R is None:
            continue
        tgt_calls += 1
        rec = decompose_target_conic(F, curve, R)
        if rec is None:
            continue
        total_log = 0
        for x_fp, (_, y_ext) in rec:
            oid, e, canon_y = x_to_orbit[x_fp]
            sign = 1 if y_ext == canon_y else -1
            coeff = (sign * pow(lam, e, n)) % n
            total_log = (total_log + coeff * orbit_logs[oid]) % n
        recovered_k = (total_log - gamma) % n
    t_tgt = perf_counter() - t_tgt0

    assert recovered_k == secret_k
    assert scalar_mul(curve, recovered_k, G) == Q

    return {
        'p': p,
        'b_ext': b_ext,
        'prime_order_n': n,
        'q_bits': n.bit_length(),
        'lifting_x': n_lifting_x,
        'glv_orbits': n_orbits,
        'secret_k': secret_k,
        'recovered_k': recovered_k,
        'match': recovered_k == secret_k,
        'relation_calls': calls,
        'relations_collected': len(rows),
        'hit_rate': len(rows) / calls,
        'target_calls': tgt_calls,
        'curve_find_s': t_curve,
        'fb_build_s': t_fb,
        'relation_collect_s': t_rel,
        'linear_algebra_s': t_la,
        'target_extract_s': t_tgt,
        'total_attack_s': t_fb + t_rel + t_la + t_tgt,
    }


def main():
    out = []
    for p in (103, 307):
        res = run_ecdlp_demo(p)
        out.append(res)
        print(
            f"p={res['p']:3d} (~{res['q_bits']}-bit prime n={res['prime_order_n']}) | "
            f"lifting_x={res['lifting_x']} -> GLV orbits={res['glv_orbits']} | "
            f"rels={res['relations_collected']}/{res['relation_calls']} ({res['hit_rate']*100:.1f}%) | "
            f"collect={res['relation_collect_s']:.2f}s LA={res['linear_algebra_s']*1000:.1f}ms "
            f"target={res['target_extract_s']*1000:.1f}ms ({res['target_calls']} calls) | "
            f"RECOVERED k={res['recovered_k']} == secret_k ({res['match']})",
            flush=True,
        )
    dest = ROOT / 'ecdlp_fp3_demo_results.json'
    dest.write_text(json.dumps(out, indent=2) + '\n')
    print(f'Saved {dest}', flush=True)


if __name__ == '__main__':
    main()
