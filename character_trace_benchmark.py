#!/usr/bin/env python3
"""Matched A/B/C inline solver benchmark for quadratic-character constraints.

Strict worker boundary: worker receives only {p, target, d, constants} plus
arm ('A', 'B', 'C'), timeout, and seed. No point lists, root lists, oracle
outcomes, or witnesses are passed to the worker.
"""
import argparse
from collections import Counter
import hashlib
import json
import multiprocessing as mp
import os
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
BUNDLE = ROOT / 'solver_research/ecc_compact_solver_bundle'
sys.path.insert(0, str(ROOT / '.pylibs'))
sys.path.insert(0, str(BUNDLE))
os.environ.setdefault('SYMPY_GROUND_TYPES', 'python')

import cvc5
from cvc5.pythonic import FiniteFieldElem, FiniteFieldSort, FiniteFieldVal, SolverFor, sat
import flint
from flint import nmod_poly
import sympy

from five_point_research.quintic.quintic_circuit import (
    build_quintic_circuit,
    evaluate_circuit,
    QuinticResidueRing,
    eval_poly,
)
from five_point_research.baseline.five_sum_baseline import dickson
from new_research.orbit_relation_experiment import verify_relation


ARM_ORDERS = [
    ('A', 'B', 'C'),
    ('B', 'C', 'A'),
    ('C', 'A', 'B'),
    ('A', 'C', 'B'),
    ('B', 'A', 'C'),
]


def add_character_power_wires(circuit):
    """Add shared binary-squaring wires for V = (X^3 + 7)^((p-1)/2) mod C."""
    p = circuit['p']
    dag = circuit['dag']
    q = circuit['outputs']['quintic']
    ring = QuinticResidueRing(dag, q[:5])
    base = [dag.constant(7), dag.zero, dag.zero, dag.one, dag.zero]
    exp = (p - 1) // 2
    res = None
    cur = base
    while exp > 0:
        if exp & 1:
            res = cur if res is None else ring.multiply(res, cur)
        exp >>= 1
        if exp > 0:
            cur = ring.multiply(cur, cur, square=True)
    assert res is not None
    return res, ring


def add_newton_trace_wire(circuit, v_wires):
    """Compute Tr(V) = sum_{j=0}^4 v_j * s_j using shared Newton power sums."""
    dag = circuit['dag']
    q = circuit['outputs']['quintic']
    # q = [e, d, c, b, a, 1] => q[5-k] is e_k (coefficient of X^{5-k}).
    sums = [dag.constant(5)]
    for k in range(1, 5):
        terms = [(q[5 - k], -k)]
        for j in range(1, k):
            terms.append((dag.multiply(q[5 - j], sums[k - j]), -1))
        sums.append(dag.linear(terms))
    trace_terms = [(v_wires[0], 5)] + [
        (dag.multiply(v_wires[j], sums[j]), 1) for j in range(1, 5)
    ]
    return dag.linear(trace_terms)


def reachable_nodes(nodes, outputs):
    active = set()
    todo = list(outputs)
    while todo:
        idx = todo.pop()
        if idx in active:
            continue
        active.add(idx)
        node = nodes[idx]
        if node[0] == 'multiply':
            todo.extend(node[1:])
        elif node[0] == 'linear':
            todo.extend(w for w, _ in node[2])
    return active


def poly_mul_mod_p(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            out[i + j] = (out[i + j] + av * bv) % p
    return out


def poly_sub_mod_p(a, b, p):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]


def lift_and_verify_strict(circuit, parameters):
    """Independent verification factoring only the returned degree-5 quintic C."""
    p = circuit['p']
    target = circuit['target']
    r, yR = target
    d = circuit['d']
    constants = set(circuit['fiber_constants'])

    out, _ = evaluate_circuit(circuit, parameters)
    assert out['membership_remainder'] == [0] * 5
    assert out['norm_linear_division_remainder'] == 0

    cc = out['quintic']
    assert len(cc) == 6 and cc[5] % p == 1
    assert eval_poly(cc, r, p) != 0

    a2, a1, s, t = [int(v) % p for v in parameters]
    a0 = int(out['a0']) % p
    a_poly = [a0, a1, a2, 1]
    b_poly = [t, s]

    # Check signed anchor incidence and full polynomial norm identity.
    assert (eval_poly(a_poly, r, p) - yR * eval_poly(b_poly, r, p)) % p == 0
    norm_lhs = poly_sub_mod_p(
        poly_mul_mod_p(a_poly, a_poly, p),
        poly_mul_mod_p([7 % p, 0, 0, 1], poly_mul_mod_p(b_poly, b_poly, p), p),
        p,
    )
    norm_rhs = poly_mul_mod_p([(-r) % p, 1], cc, p)
    assert norm_lhs == norm_rhs

    # Factor only the degree-5 quintic C.
    roots = nmod_poly(cc, p).roots()
    assert len(roots) == 5 and all(int(mult) == 1 for _, mult in roots)
    assert eval_poly(b_poly, r, p) != 0

    points = []
    for root, _ in roots:
        x = int(root)
        assert x != r
        den = (s * x + t) % p
        assert den != 0
        y = (-eval_poly(a_poly, x, p) * pow(den, -1, p)) % p
        assert (y * y - (x * x * x + 7)) % p == 0
        assert dickson(x, d, p) in constants
        assert (eval_poly(a_poly, x, p) + den * y) % p == 0
        points.append((x, y))

    assert verify_relation(points, target, p)
    return [list(pt) for pt in points], [int(v) % p for v in cc]


def worker(connection, spec, arm, timeout, seed):
    try:
        started = perf_counter()
        p = int(spec['p'])
        target = tuple(int(v) for v in spec['target'])
        d = int(spec['d'])
        constants = [int(c) for c in spec['constants']]
        assert p < 2 ** 64
        assert dickson(target[0], d, p) not in constants

        circuit = build_quintic_circuit(p, target, d, constants)
        dag = circuit['dag']
        membership_wires = list(circuit['outputs']['membership_remainder'])
        extra_wires = []
        v_wires = None
        trace_wire = None
        char_ring_stats = {}

        if arm in ('B', 'C'):
            v_wires, char_ring = add_character_power_wires(circuit)
            char_ring_stats = {
                'char_residue_multiplications': char_ring.multiplication_requests,
                'char_residue_squarings': char_ring.squaring_requests,
            }
            if arm == 'B':
                trace_wire = add_newton_trace_wire(circuit, v_wires)
                extra_wires = [trace_wire]
            else:
                extra_wires = list(v_wires)

        active = reachable_nodes(dag.nodes, membership_wires + extra_wires)
        active_counts = Counter(dag.nodes[i][0] for i in active)
        circuit_built = perf_counter()

        field = FiniteFieldSort(p)
        value = lambda k: FiniteFieldVal(int(k) % p, field)
        variables = [FiniteFieldElem(name, field) for name in ('a2', 'a1', 's', 't')]

        terms = {}
        for idx, node in enumerate(dag.nodes):
            if idx not in active:
                continue
            kind = node[0]
            if kind == 'constant':
                term = value(node[1])
            elif kind == 'input':
                term = variables[node[1]]
            elif kind == 'multiply':
                term = terms[node[1]] * terms[node[2]]
            elif kind == 'linear':
                term = value(node[1])
                for wire, coeff in node[2]:
                    term = term + value(coeff) * terms[wire]
            else:
                raise ValueError(kind)
            terms[idx] = term

        solver = SolverFor('QF_FF')
        solver.set('produce-models', True)
        solver.set('tlimit-per', max(1, int(timeout * 1000)))
        solver.set('ff-solver', 'split')
        solver.set('seed', int(seed))

        zero = value(0)
        equations = 0
        for w in membership_wires:
            solver.add(terms[w] == zero)
            equations += 1
        if arm == 'B':
            solver.add(terms[trace_wire] == value(5))
            equations += 1
        elif arm == 'C':
            solver.add(terms[v_wires[0]] == value(1))
            equations += 1
            for w in v_wires[1:]:
                solver.add(terms[w] == zero)
                equations += 1

        built = perf_counter()
        pre_meta = {
            'arm': arm,
            'encoding': 'inline',
            'backend': 'split',
            'seed': int(seed),
            'declared_input_variables': 4,
            'named_auxiliary_variables': 0,
            'equations': equations,
            'circuit_nodes': len(active),
            'circuit_multiplications': active_counts['multiply'],
            'circuit_linear_nodes': active_counts['linear'],
            'circuit_build_seconds': circuit_built - started,
            'native_expression_build_seconds': built - circuit_built,
            **char_ring_stats,
        }
        connection.send(('pre_solve', pre_meta))

        status = solver.check()
        solved = perf_counter()

        result = {
            'status': str(status),
            'reason_unknown': str(solver.reason_unknown()) if str(status) == 'unknown' else None,
            **pre_meta,
            'solve_seconds': solved - built,
            'verification_before_cap': True,
            'verified_relation': False,
        }

        if status == sat:
            model = solver.model()
            params = [model[v].as_long() % p for v in variables]
            points, quintic = lift_and_verify_strict(circuit, params)
            result['parameters'] = params
            result['quintic_coefficients'] = quintic
            result['reconstructed_points'] = points
            result['verified_relation'] = True

        result['lifting_verification_seconds'] = perf_counter() - solved
        result['total_seconds'] = perf_counter() - started
        result['peak_rss_kb'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        connection.send(('done', result))
    except Exception as err:
        connection.send(('done', {
            'status': 'error',
            'error': repr(err),
            'arm': arm,
            'encoding': 'inline',
            'backend': 'split',
            'seed': int(seed),
            'verification_before_cap': False,
            'verified_relation': False,
            'peak_rss_kb': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        }))
    finally:
        connection.close()


def run_one(spec, arm, timeout, external_cap, seed):
    ctx = mp.get_context('spawn')
    read, write = ctx.Pipe(duplex=False)
    proc = ctx.Process(target=worker, args=(write, spec, arm, timeout, seed))
    started = perf_counter()
    proc.start()
    write.close()
    proc.join(external_cap)
    pre_meta = {}
    final_result = None
    def drain_pipe():
        nonlocal pre_meta, final_result
        while read.poll():
            try:
                tag, payload = read.recv()
            except EOFError:
                break
            if tag == 'pre_solve':
                pre_meta = payload
            elif tag == 'done':
                final_result = payload

    drain_pipe()
    if proc.is_alive():
        proc.terminate()
        proc.join(1.0)
        if proc.is_alive():
            proc.kill()
            proc.join()
        drain_pipe()
        result = {
            **pre_meta,
            'status': 'timeout',
            'reason_unknown': 'external_cap_during_solve' if pre_meta else 'external_cap_during_build',
            'arm': arm,
            'encoding': 'inline',
            'backend': 'split',
            'seed': int(seed),
            'verification_before_cap': False,
            'verified_relation': False,
            'peak_rss_kb': None,
        }
    elif final_result is not None:
        result = final_result
    else:
        result = {
            **pre_meta,
            'status': 'worker_exit',
            'exitcode': proc.exitcode,
            'arm': arm,
            'encoding': 'inline',
            'backend': 'split',
            'seed': int(seed),
            'verification_before_cap': False,
            'verified_relation': False,
            'peak_rss_kb': None,
        }
    read.close()
    result['wall_seconds'] = perf_counter() - started
    result['tlimit_seconds'] = timeout
    result['external_cap_seconds'] = external_cap
    return result


def load_corpus_tasks():
    corpus_path = BUNDLE / 'compact_solver_research/baseline/compact_solver_corpus.json'
    corpus_bytes = corpus_path.read_bytes()
    corpus_sha256 = hashlib.sha256(corpus_bytes).hexdigest()
    corpus = json.loads(corpus_bytes)
    tasks = []
    for case in corpus['cases']:
        p = case['p']
        d = case['d']
        constants = case['constants']
        for entry in case['targets']:
            tasks.append({
                'input_id': entry['id'],
                'p': p,
                'kind': entry['kind'],
                'index': entry['index'],
                'expected_primary_status': entry['expected_primary_status'],
                'spec': {
                    'p': p,
                    'target': entry['target'],
                    'd': d,
                    'constants': constants,
                },
            })
    return tasks, corpus_sha256


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--smoke', action='store_true', help='Run 1 SAT + 1 UNSAT smoke check across A/B/C')
    parser.add_argument('--seed', type=int, default=20261204)
    parser.add_argument('--budget-seconds', type=float, default=1800.0)
    parser.add_argument('--output', type=Path, default=ROOT / 'character_trace_raw_results.jsonl')
    args = parser.parse_args()

    tasks, corpus_sha256 = load_corpus_tasks()

    if args.smoke:
        # Pick 1 small UNSAT (p433 or p823) and 1 small SAT (p433).
        sat_task = next(t for t in tasks if t['p'] == 433 and t['expected_primary_status'] == 'sat')
        unsat_task = next(t for t in tasks if t['p'] == 433 and t['expected_primary_status'] == 'unsat')
        for task in (sat_task, unsat_task):
            for arm in ('A', 'B', 'C'):
                res = run_one(task['spec'], arm, timeout=2.0, external_cap=2.5, seed=args.seed)
                print(json.dumps({
                    'input_id': task['input_id'],
                    'expected': task['expected_primary_status'],
                    'arm': arm,
                    'status': res['status'],
                    'verified': res['verified_relation'],
                    'nodes': res.get('circuit_nodes'),
                    'muls': res.get('circuit_multiplications'),
                    'eqs': res.get('equations'),
                    'solve_s': round(res.get('solve_seconds', -1), 4),
                    'wall_s': round(res['wall_seconds'], 4),
                }), flush=True)
                if res['status'] in ('sat', 'unsat'):
                    assert res['status'] == task['expected_primary_status'], f'Mismatch: {res}'
        return

    meta = {
        'corpus_sha256': corpus_sha256,
        'seed': args.seed,
        'python': platform.python_version(),
        'platform': platform.platform(),
        'cpu_count': os.cpu_count(),
        'cvc5_gpl': cvc5.__version__,
        'python_flint': flint.__version__,
        'sympy': sympy.__version__,
        'budget_seconds': args.budget_seconds,
    }
    (ROOT / 'character_trace_run_meta.json').write_text(json.dumps(meta, indent=2) + '\n')

    # Truncate/start fresh output file for this clean run.
    args.output.write_text('')
    run_start = perf_counter()

    def execute_stage(stage_name, stage_tasks, reps, tlimit, ext_cap):
        completed = 0
        for rep in range(reps):
            order = ARM_ORDERS[rep % len(ARM_ORDERS)]
            for task in stage_tasks:
                for arm in order:
                    elapsed = perf_counter() - run_start
                    if elapsed >= args.budget_seconds:
                        print(f'BUDGET_REACHED at {elapsed:.1f}s during {stage_name} rep={rep}', flush=True)
                        return False, completed
                    res = run_one(task['spec'], arm, timeout=tlimit, external_cap=ext_cap, seed=args.seed)
                    row = {
                        'stage': stage_name,
                        'repetition': rep,
                        'arm_order': list(order),
                        'input_id': task['input_id'],
                        'p': task['p'],
                        'kind': task['kind'],
                        'index': task['index'],
                        'expected_primary_status': task['expected_primary_status'],
                        **res,
                    }
                    # Sanity check correctness on completed answers.
                    if row['status'] in ('sat', 'unsat'):
                        row['matches_oracle'] = (row['status'] == task['expected_primary_status'])
                    else:
                        row['matches_oracle'] = None
                    with args.output.open('a') as fh:
                        fh.write(json.dumps(row) + '\n')
                        fh.flush()
                    completed += 1
            print(
                f'[{stage_name}] finished rep {rep + 1}/{reps} '
                f'(rows={completed}, elapsed={perf_counter() - run_start:.1f}s)',
                flush=True,
            )
        return True, completed

    ok1, n1 = execute_stage('stage1', tasks, reps=5, tlimit=2.0, ext_cap=2.5)
    stage2_tasks = [t for t in tasks if t['p'] in (8467, 131371)]
    if ok1:
        ok2, n2 = execute_stage('stage2', stage2_tasks, reps=3, tlimit=10.0, ext_cap=12.0)
    else:
        ok2, n2 = False, 0

    print(
        f'DONE stage1_ok={ok1} ({n1} rows) stage2_ok={ok2} ({n2} rows) '
        f'total_elapsed={perf_counter() - run_start:.1f}s',
        flush=True,
    )


if __name__ == '__main__':
    main()
