#!/usr/bin/env python3
"""Benchmark: msolve (F4+FGLM) vs cvc5-gpl vs distinct-abscissa MITM baseline,
plus controlled (p, deg H) axis sweeps and GLV-invariant H(X^3) factor bases.
"""
import ast
from collections import defaultdict
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parent
BUNDLE = ROOT / 'solver_research/ecc_compact_solver_bundle'
MSOLVE_BIN = ROOT / '.mamba_solvers/bin/msolve'
sys.path.insert(0, str(ROOT / '.pylibs'))
sys.path.insert(0, str(BUNDLE))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

from flint import nmod_poly
from sympy.polys.domains import GF
from sympy.polys.rings import ring

from five_point_research.quintic.quintic_circuit import (
    build_quintic_circuit,
    evaluate_circuit,
    eval_poly,
    QuinticResidueRing,
    QuadraticDAG,
)
from five_point_research.baseline.five_sum_baseline import dickson
from new_research.orbit_relation_experiment import verify_relation
from secp256k1_mapping_lab import Curve
from character_trace_benchmark import lift_and_verify_strict, run_one as run_cvc5_one


def fmt_sympy_poly(poly, vnames):
    parts = []
    for exps, coeff in poly.to_dict().items():
        c = int(coeff)
        if not c:
            continue
        mons = [vn if e == 1 else f'{vn}^{e}' for vn, e in zip(vnames, exps) if e]
        if not mons:
            parts.append(str(c))
        elif c == 1:
            parts.append('*'.join(mons))
        else:
            parts.append(f'{c}*' + '*'.join(mons))
    return ' + '.join(parts) if parts else '0'


def expand_4var_circuit(circuit):
    """Expand the 5 membership_remainder outputs into F_p[a2, a1, s, t]."""
    p = circuit['p']
    dag = circuit['dag']
    rg, *inputs = ring('a2,a1,s,t', GF(p))
    polys = []
    for node in dag.nodes:
        k = node[0]
        if k == 'constant':
            pl = rg(node[1])
        elif k == 'input':
            pl = inputs[node[1]]
        elif k == 'multiply':
            pl = polys[node[1]] * polys[node[2]]
        else:
            pl = rg(node[1])
            for w, coeff in node[2]:
                pl = pl + coeff * polys[w]
        polys.append(pl)
    outs = [polys[i] for i in circuit['outputs']['membership_remainder']]
    return outs


def parse_msolve_rur_solutions(txt, p):
    """Parse msolve finite-field parametrization output and extract all F_p solutions."""
    clean = txt.strip()
    if clean.endswith(':'):
        clean = clean[:-1]
    data = ast.literal_eval(clean)
    if data == [-1]:
        return 'unsat', []
    dim = data[0]
    if dim != 0:
        return f'pos_dim_{dim}', []
    payload = data[1]
    # payload = [char, nvars, n_blocks, vnames, linform, [1, [elim, denom, [p0, p1, p2]]]]
    # Note: for n_blocks > 1 or single block, handle list of blocks.
    nvars = payload[1]
    linform = payload[4]
    block_list = payload[5]
    # msolve format: [1, [elim_poly, denom_poly, [param_0, ..., param_{n-2}]]]
    # Check if block_list[0] is int (number of components) followed by component(s)
    components = block_list[1:] if isinstance(block_list[0], int) else [block_list]
    sols = []
    for comp in components:
        elim_deg, elim_coeffs = comp[0]
        denom_deg, denom_coeffs = comp[1]
        param_polys = [entry[0][1] for entry in comp[2]]
        roots = nmod_poly([c % p for c in elim_coeffs], p).roots()
        for root, _ in roots:
            t_val = int(root)
            den = eval_poly(denom_coeffs, t_val, p)
            if den == 0:
                continue
            inv_den = pow(den, -1, p)
            # msolve convention: x_i = -param_i(t)/denom(t) mod p for i = 0..n-2
            # and sum_{i} linform[i] * x_i = t_val.
            xs = [(-eval_poly(pc, t_val, p) * inv_den) % p for pc in param_polys]
            # Solve for last variable using linform (usually [0, 0, 0, 1]).
            last_coeff = linform[-1] % p
            rem = (t_val - sum(linform[i] * xs[i] for i in range(nvars - 1))) % p
            x_last = (rem * pow(last_coeff, -1, p)) % p
            sols.append(xs + [x_last])
    return 'zero_dim', sols


def solve_msolve_4var(spec, threads=1, timeout=20.0):
    """Strict-boundary msolve F4+FGLM solver on the 4-variable expanded system."""
    started = perf_counter()
    p = int(spec['p'])
    target = tuple(int(v) for v in spec['target'])
    d = int(spec['d'])
    constants = [int(c) for c in spec['constants']]

    circuit = build_quintic_circuit(p, target, d, constants)
    t_circ = perf_counter()
    outs = expand_4var_circuit(circuit)
    t_exp = perf_counter()

    vnames = ['a2', 'a1', 's', 't']
    degs = [max((sum(e) for e in f.to_dict()), default=0) for f in outs]
    terms = [len(f) for f in outs]
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_sympy_poly(f, vnames) for f in outs) + '\n'

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        t_ms0 = perf_counter()
        try:
            proc = subprocess.run(
                [str(MSOLVE_BIN), '-t', str(threads), '-f', str(inp), '-o', str(out)],
                capture_output=True,
                text=True,
                timeout=timeout,
            )
            t_ms = perf_counter() - t_ms0
        except subprocess.TimeoutExpired:
            return {
                'status': 'timeout',
                'threads': threads,
                'degs': degs,
                'terms': terms,
                'expand_seconds': t_exp - t_circ,
                'msolve_seconds': timeout,
                'total_seconds': perf_counter() - started,
                'verified_relation': False,
            }
        if proc.returncode != 0 or not out.exists():
            return {
                'status': 'error',
                'returncode': proc.returncode,
                'stderr': proc.stderr[-300:],
                'threads': threads,
                'total_seconds': perf_counter() - started,
                'verified_relation': False,
            }
        txt = out.read_text()

    t_parse0 = perf_counter()
    kind, sols = parse_msolve_rur_solutions(txt, p)
    verified = False
    good_params = None
    good_points = None
    for params in sols:
        try:
            pts, _ = lift_and_verify_strict(circuit, params)
            verified = True
            good_params = params
            good_points = pts
            break
        except AssertionError:
            continue
    t_parse = perf_counter() - t_parse0

    if verified:
        status = 'sat'
    elif kind in ('unsat', 'zero_dim'):
        status = 'unsat'
    else:
        status = kind

    return {
        'status': status,
        'rur_kind': kind,
        'fp_solutions_found': len(sols),
        'threads': threads,
        'degs': degs,
        'terms': terms,
        'expand_seconds': t_exp - t_circ,
        'msolve_seconds': t_ms,
        'parse_verify_seconds': t_parse,
        'total_seconds': perf_counter() - started,
        'verified_relation': verified,
        'parameters': good_params,
        'reconstructed_points': good_points,
    }


def run_distinct_abscissa_mitm(case):
    """Matched combinatorial baseline: exact distinct-abscissa 2+3 MITM table.

    Charges cold setup (factor-base discovery from {p, d, constants} + 2-point table)
    and per-target query + verification.
    """
    p = case['p']
    d = case['d']
    constants = set(case['constants'])
    curve = Curve(p)

    # Cold setup: discover factor-base points strictly from {p, d, constants}
    # by factoring D_d(X) - c_j over F_p via FLINT (not scanning all p elements!).
    t0 = perf_counter()
    # Build Dickson polynomial D_d(X) mod p via recurrence D_0=2, D_1=X, D_k = X*D_{k-1} - D_{k-2}
    x_poly = nmod_poly([0, 1], p)
    d_prev2 = nmod_poly([2 % p], p)
    d_prev1 = x_poly
    if d == 1:
        dd_poly = d_prev1
    else:
        for _ in range(2, d + 1):
            d_cur = x_poly * d_prev1 - d_prev2
            d_prev2, d_prev1 = d_prev1, d_cur
        dd_poly = d_prev1

    raw_roots = []
    for c in constants:
        f_c = dd_poly - nmod_poly([c % p], p)
        for rt, _ in f_c.roots():
            raw_roots.append(int(rt))
    raw_roots = sorted(set(raw_roots))

    # Lift to curve points (both signs)
    xs_pts = []  # list of (x, [(x, y), (x, -y)])
    for x in raw_roots:
        rhs = (x * x * x + 7) % p
        if rhs == 0:
            xs_pts.append((x, [(x, 0)]))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Find sqrt via nmod_poly(Y^2 - rhs)
            rts = nmod_poly([(-rhs) % p, 0, 1], p).roots()
            ys = sorted(int(r) for r, _ in rts)
            xs_pts.append((x, [(x, ys[0]), (x, ys[1])]))
    t_fb = perf_counter() - t0

    # Build 2-point sum table keyed by sum point -> list of (x_pair_frozenset, (P1, P2))
    t_tbl0 = perf_counter()
    pair_table = defaultdict(list)
    n_x = len(xs_pts)
    for i in range(n_x):
        xi, pts_i = xs_pts[i]
        for j in range(i + 1, n_x):
            xj, pts_j = xs_pts[j]
            for pi in pts_i:
                for pj in pts_j:
                    s_pt = curve.add(pi, pj)
                    pair_table[s_pt].append((xi, xj, pi, pj))
    t_tbl = perf_counter() - t_tbl0

    # Query each target via 3-point sums (distinct abscissae from each other and from target & pair)
    target_results = []
    for entry in case['targets']:
        target = tuple(entry['target'])
        rx = target[0]
        tq0 = perf_counter()
        found = None
        for i in range(n_x):
            xi, pts_i = xs_pts[i]
            if xi == rx:
                continue
            for j in range(i + 1, n_x):
                xj, pts_j = xs_pts[j]
                if xj == rx:
                    continue
                for k in range(j + 1, n_x):
                    xk, pts_k = xs_pts[k]
                    if xk == rx:
                        continue
                    for pi in pts_i:
                        for pj in pts_j:
                            s2 = curve.add(pi, pj)
                            for pk in pts_k:
                                s3 = curve.add(s2, pk)
                                need = curve.add(target, curve.neg(s3))
                                bucket = pair_table.get(need)
                                if not bucket:
                                    continue
                                for xa, xb, pa, pb in bucket:
                                    if xa not in (xi, xj, xk, rx) and xb not in (xi, xj, xk, rx):
                                        cand = [pi, pj, pk, pa, pb]
                                        assert verify_relation(cand, target, p)
                                        found = cand
                                        break
                                if found:
                                    break
                            if found:
                                break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        tq = perf_counter() - tq0
        status = 'sat' if found else 'unsat'
        assert status == entry['expected_primary_status']
        target_results.append({
            'input_id': entry['id'],
            'status': status,
            'query_seconds': tq,
        })

    return {
        'p': p,
        'd': d,
        'lifting_x_count': n_x,
        'pair_table_entries': sum(len(v) for v in pair_table.values()),
        'fb_discovery_seconds': t_fb,
        'table_build_seconds': t_tbl,
        'cold_setup_seconds': t_fb + t_tbl,
        'targets': target_results,
    }


def make_synthetic_instance(p, d, n_fibers, glv=False, seed=42):
    """Create a synthetic (p, target, H) instance with controlled deg(H) = d * n_fibers.

    If glv=True (requires p % 3 == 1), constructs H(X) = prod_j (X^3 - c_j) of degree 3 * n_fibers
    so H is invariant under the GLV endomorphism x -> beta * x.
    """
    rng = random.Random(seed + p * 17 + n_fibers * 31 + (1000 if glv else 0))
    curve = Curve(p)

    # Pick random lifting points on y^2 = x^3 + 7
    def random_curve_point():
        while True:
            x = rng.randrange(1, p)
            rhs = (x * x * x + 7) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                rts = nmod_poly([(-rhs) % p, 0, 1], p).roots()
                y = int(rts[0][0])
                if rng.randrange(2):
                    y = (-y) % p
                return (x, y)

    if glv:
        assert p % 3 == 1
        # Find primitive cube root of unity beta in F_p
        for g in range(2, p):
            beta = pow(g, (p - 1) // 3, p)
            if beta != 1:
                break
        constants = []
        used_x = set()
        fb_points = []
        while len(constants) < n_fibers:
            pt = random_curve_point()
            c = pow(pt[0], 3, p)
            if c in constants:
                continue
            orbit_x = [pt[0], (beta * pt[0]) % p, (beta * beta * pt[0]) % p]
            if len(set(orbit_x)) != 3 or any(x in used_x for x in orbit_x):
                continue
            constants.append(c)
            used_x.update(orbit_x)
            for ox in orbit_x:
                fb_points.append((ox, pt[1]))
                fb_points.append((ox, (-pt[1]) % p))
        # Build a planted SAT target as sum of 5 distinct-x points from fb_points (with x(R) not in used_x)
        while True:
            chosen_x = rng.sample(sorted(used_x), 5)
            chosen_pts = []
            for cx in chosen_x:
                cands = [pt for pt in fb_points if pt[0] == cx]
                chosen_pts.append(rng.choice(cands))
            acc = None
            for pt in chosen_pts:
                acc = curve.add(acc, pt)
            if acc is not None and acc[0] not in used_x and acc[1] != 0:
                target = acc
                break
        return {
            'p': p, 'd': 3, 'constants': constants, 'target': list(target),
            'glv': True, 'deg_H': 3 * n_fibers, 'lifting_x': len(used_x),
            'indep_log_vars': len(used_x) // 3,
        }
    else:
        # Standard Dickson fibers D_d(X) - c_j
        x_poly = nmod_poly([0, 1], p)
        d_prev2 = nmod_poly([2 % p], p)
        d_prev1 = x_poly
        for _ in range(2, d + 1):
            d_cur = x_poly * d_prev1 - d_prev2
            d_prev2, d_prev1 = d_prev1, d_cur
        dd_poly = d_prev1

        for attempt in range(50):
            constants = []
            used_x = set()
            fb_points = []
            while len(constants) < n_fibers:
                pt = random_curve_point()
                c = dickson(pt[0], d, p)
                if c in constants:
                    continue
                rts = (dd_poly - nmod_poly([c % p], p)).roots()
                if len(rts) != d or any(int(m) != 1 for _, m in rts):
                    continue
                rx_list = [int(r) for r, _ in rts]
                if any(x in used_x or (x * x * x + 7) % p == 0 for x in rx_list):
                    continue
                constants.append(c)
                used_x.update(rx_list)
                for rx in rx_list:
                    rhs = (rx * rx * rx + 7) % p
                    if pow(rhs, (p - 1) // 2, p) == 1:
                        yrts = nmod_poly([(-rhs) % p, 0, 1], p).roots()
                        for yr, _ in yrts:
                            fb_points.append((rx, int(yr)))
            lifting_x = sorted({pt[0] for pt in fb_points})
            if len(lifting_x) >= 5:
                break
        assert len(lifting_x) >= 5
        while True:
            chosen_x = rng.sample(lifting_x, 5)
            chosen_pts = [rng.choice([pt for pt in fb_points if pt[0] == cx]) for cx in chosen_x]
            acc = None
            for pt in chosen_pts:
                acc = curve.add(acc, pt)
            if acc is not None and acc[0] not in used_x and acc[1] != 0:
                target = acc
                break
        return {
            'p': p, 'd': d, 'constants': constants, 'target': list(target),
            'glv': False, 'deg_H': d * n_fibers, 'lifting_x': len(lifting_x),
            'indep_log_vars': len(lifting_x),
        }


def build_glv_quintic_circuit(p, target, constants):
    """Compact quintic circuit for GLV-invariant H(X) = prod_j (X^3 - c_j)."""
    r, y = target
    dag = QuadraticDAG(p)
    a2, a1, s, t = [dag.input(name) for name in ('a2', 'a1', 's', 't')]
    a0 = dag.linear(((a2, -r * r), (a1, -r), (s, r * y), (t, y)), -r * r * r)
    squares = {name: dag.multiply(wire, wire)
               for name, wire in (('a2', a2), ('a1', a1), ('a0', a0), ('s', s), ('t', t))}
    st = dag.multiply(s, t)
    n = [None] * 7
    n[6] = dag.one
    n[5] = dag.linear(((a2, 2), (squares['s'], -1)))
    n[4] = dag.linear(((squares['a2'], 1), (a1, 2), (st, -2)))
    n[3] = dag.linear(((a0, 2), (dag.multiply(a2, a1), 2), (squares['t'], -1)))
    n[2] = dag.linear(((squares['a1'], 1), (dag.multiply(a2, a0), 2), (squares['s'], -7)))
    n[1] = dag.linear(((dag.multiply(a1, a0), 2), (st, -14)))
    n[0] = dag.linear(((squares['a0'], 1), (squares['t'], -7)))
    c = [dag.zero] * 6
    c[5] = dag.one
    for j in range(5, 0, -1):
        c[j - 1] = dag.linear(((n[j], 1), (c[j], r)))
    norm_remainder = dag.linear(((n[0], 1), (c[0], r)))
    ring_q = QuinticResidueRing(dag, c[:5])
    # X^3 mod C is literally [0, 0, 0, 1, 0]! Zero multiplications to form X^3!
    x3 = [dag.zero, dag.zero, dag.zero, dag.one, dag.zero]
    factors = [ring_q.subtract_constant(x3, constant) for constant in constants]
    while len(factors) > 1:
        factors = [ring_q.multiply(factors[i], factors[i + 1]) if i + 1 < len(factors) else factors[i]
                   for i in range(0, len(factors), 2)]
    outputs = {'a0': a0, 'quintic': c, 'norm_coefficients': n,
               'norm_linear_division_remainder': norm_remainder,
               'membership_remainder': factors[0]}
    return {'dag': dag, 'outputs': outputs, 'p': int(p), 'target': tuple(target),
            'd': 3, 'fiber_constants': list(constants)}


def solve_msolve_glv_4var(spec, threads=1, timeout=20.0):
    started = perf_counter()
    p = int(spec['p'])
    target = tuple(int(v) for v in spec['target'])
    constants = [int(c) for c in spec['constants']]

    circuit = build_glv_quintic_circuit(p, target, constants)
    t_circ = perf_counter()
    outs = expand_4var_circuit(circuit)
    t_exp = perf_counter()

    vnames = ['a2', 'a1', 's', 't']
    degs = [max((sum(e) for e in f.to_dict()), default=0) for f in outs]
    terms = [len(f) for f in outs]
    ms_text = ', '.join(vnames) + '\n' + str(p) + '\n' + ',\n'.join(fmt_sympy_poly(f, vnames) for f in outs) + '\n'

    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.ms'
        out = Path(td) / 'out.ms'
        inp.write_text(ms_text)
        t_ms0 = perf_counter()
        try:
            proc = subprocess.run(
                [str(MSOLVE_BIN), '-t', str(threads), '-f', str(inp), '-o', str(out)],
                capture_output=True, text=True, timeout=timeout,
            )
            t_ms = perf_counter() - t_ms0
        except subprocess.TimeoutExpired:
            return {'status': 'timeout', 'threads': threads, 'degs': degs, 'terms': terms,
                    'expand_seconds': t_exp - t_circ, 'msolve_seconds': timeout,
                    'total_seconds': perf_counter() - started, 'verified_relation': False}
        txt = out.read_text() if out.exists() else ''

    kind, sols = parse_msolve_rur_solutions(txt, p)
    verified = False
    for params in sols:
        out_ev, _ = evaluate_circuit(circuit, params)
        if out_ev['membership_remainder'] != [0] * 5:
            continue
        cc = out_ev['quintic']
        rts = nmod_poly(cc, p).roots()
        if len(rts) != 5 or any(int(m) != 1 for _, m in rts):
            continue
        a2, a1, s, t = params
        a0 = out_ev['a0']
        a_poly = [a0, a1, a2, 1]
        pts = []
        ok = True
        for rt, _ in rts:
            x = int(rt)
            den = (s * x + t) % p
            if den == 0 or pow(x, 3, p) not in constants:
                ok = False; break
            y = (-eval_poly(a_poly, x, p) * pow(den, -1, p)) % p
            if (y * y - x * x * x - 7) % p != 0:
                ok = False; break
            pts.append((x, y))
        if ok and verify_relation(pts, target, p):
            verified = True
            break

    return {
        'status': 'sat' if verified else ('unsat' if kind in ('unsat', 'zero_dim') else kind),
        'rur_kind': kind,
        'fp_solutions_found': len(sols),
        'threads': threads,
        'degs': degs,
        'terms': terms,
        'expand_seconds': t_exp - t_circ,
        'msolve_seconds': t_ms,
        'total_seconds': perf_counter() - started,
        'verified_relation': verified,
    }


def main():
    corpus = json.loads((BUNDLE / 'compact_solver_research/baseline/compact_solver_corpus.json').read_text())
    results = {'corpus_mitm': [], 'corpus_msolve': [], 'axis_p_sweep': [], 'axis_deg_sweep': [], 'glv_comparison': []}

    print('=== 1. DISTINCT-ABSCISSA MITM BASELINE ON 22-TARGET CORPUS ===', flush=True)
    for case in corpus['cases']:
        mitm = run_distinct_abscissa_mitm(case)
        results['corpus_mitm'].append(mitm)
        q_times = [t['query_seconds'] for t in mitm['targets']]
        print(
            f"p={mitm['p']:6d} Bx={mitm['lifting_x_count']:2d} pairs={mitm['pair_table_entries']:5d} "
            f"cold={mitm['cold_setup_seconds']*1000:7.2f}ms query_avg={sum(q_times)/len(q_times)*1000:7.2f}ms "
            f"query_max={max(q_times)*1000:7.2f}ms",
            flush=True,
        )

    print('\n=== 2. MSOLVE 4-VAR F4+FGLM ON 22-TARGET CORPUS (t=1 and t=8) ===', flush=True)
    for case in corpus['cases']:
        p, d, constants = case['p'], case['d'], case['constants']
        if d * len(constants) > 16:
            # p=131371 has deg H = 40 -> record expansion cap explicitly rather than OOMing
            for entry in case['targets']:
                results['corpus_msolve'].append({
                    'input_id': entry['id'], 'p': p, 'deg_H': d * len(constants),
                    'expected': entry['expected_primary_status'],
                    't1': {'status': 'skipped_deg_H_40_expansion_blowup'},
                    't8': {'status': 'skipped_deg_H_40_expansion_blowup'},
                })
            print(f'p={p:6d} deg_H={d*len(constants)}: skipped 4-var dense expansion (deg_H=40)', flush=True)
            continue
        for entry in case['targets']:
            spec = {'p': p, 'target': entry['target'], 'd': d, 'constants': constants}
            r1 = solve_msolve_4var(spec, threads=1, timeout=20.0)
            r8 = solve_msolve_4var(spec, threads=8, timeout=20.0)
            if r1['status'] in ('sat', 'unsat'):
                assert r1['status'] == entry['expected_primary_status'], f"Mismatch t1 on {entry['id']}: {r1}"
            if r8['status'] in ('sat', 'unsat'):
                assert r8['status'] == entry['expected_primary_status'], f"Mismatch t8 on {entry['id']}: {r8}"
            results['corpus_msolve'].append({
                'input_id': entry['id'], 'p': p, 'deg_H': d * len(constants),
                'expected': entry['expected_primary_status'], 't1': r1, 't8': r8,
            })
            print(
                f"{entry['id']:22s} exp={entry['expected_primary_status']:5s} | "
                f"t1: {r1['status']:7s} ms={r1['msolve_seconds']:.4f}s tot={r1['total_seconds']:.4f}s | "
                f"t8: {r8['status']:7s} ms={r8['msolve_seconds']:.4f}s tot={r8['total_seconds']:.4f}s",
                flush=True,
            )

    print('\n=== 3. AXIS 1 SWEEP: FIXED deg(H)=8 (d=4, 2 fibers), VARYING p (9-bit to 30-bit) ===', flush=True)
    for p in (433, 823, 8467, 131371, 1000003, 1000000007):
        inst = make_synthetic_instance(p, d=4, n_fibers=2, glv=False, seed=101)
        r_ms = solve_msolve_4var(inst, threads=1, timeout=15.0)
        r_cv = run_cvc5_one(inst, arm='A', timeout=5.0, external_cap=6.0, seed=20261204)
        results['axis_p_sweep'].append({'inst': inst, 'msolve_1t': r_ms, 'cvc5_A': r_cv})
        print(
            f"p={p:10d} (bits={p.bit_length():2d}) deg_H=8 | "
            f"msolve_1t={r_ms['status']:7s} {r_ms['msolve_seconds']:.4f}s (tot {r_ms['total_seconds']:.4f}s) | "
            f"cvc5_A={r_cv['status']:7s} wall={r_cv['wall_seconds']:.4f}s",
            flush=True,
        )

    print('\n=== 4. AXIS 2 SWEEP: FIXED p=131371, VARYING deg(H) ===', flush=True)
    for d, nf in ((3, 2), (4, 2), (5, 2), (4, 3), (2, 7)):
        deg_h = d * nf
        inst = make_synthetic_instance(131371, d=d, n_fibers=nf, glv=False, seed=202)
        r1 = solve_msolve_4var(inst, threads=1, timeout=20.0)
        r8 = solve_msolve_4var(inst, threads=8, timeout=20.0)
        results['axis_deg_sweep'].append({'inst': inst, 'msolve_1t': r1, 'msolve_8t': r8})
        print(
            f"p=131371 d={d} nf={nf} deg_H={deg_h:2d} eq_degs={r1['degs']} | "
            f"t1={r1['status']:7s} {r1['msolve_seconds']:.4f}s | "
            f"t8={r8['status']:7s} {r8['msolve_seconds']:.4f}s",
            flush=True,
        )

    print('\n=== 5. GLV-INVARIANT H(X)=prod(X^3 - c_j) vs DICKSON AT MATCHED deg(H) (p=131371) ===', flush=True)
    for nf in (2, 3, 4):
        deg_h = 3 * nf
        inst_glv = make_synthetic_instance(131371, d=3, n_fibers=nf, glv=True, seed=303)
        r1 = solve_msolve_glv_4var(inst_glv, threads=1, timeout=20.0)
        r8 = solve_msolve_glv_4var(inst_glv, threads=8, timeout=20.0)
        results['glv_comparison'].append({'inst': inst_glv, 'msolve_1t': r1, 'msolve_8t': r8})
        print(
            f"GLV p=131371 deg_H={deg_h:2d} Bx={inst_glv['lifting_x']:2d} indep_logs={inst_glv['indep_log_vars']} "
            f"eq_degs={r1['degs']} terms={r1['terms']} | "
            f"t1={r1['status']:7s} {r1['msolve_seconds']:.4f}s | "
            f"t8={r8['status']:7s} {r8['msolve_seconds']:.4f}s",
            flush=True,
        )

    dest = ROOT / 'algebraic_solver_results.json'
    dest.write_text(json.dumps(results, indent=2) + '\n')
    print(f'\nSaved {dest}', flush=True)


if __name__ == '__main__':
    main()
