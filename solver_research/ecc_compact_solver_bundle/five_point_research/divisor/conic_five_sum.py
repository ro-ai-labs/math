#!/usr/bin/env python3
"""Bounded divisor-based five-sum experiment on y^2=x^3+7.

Fix P1,P2,-R at distinct x, normalize a(x) monic cubic, and use
f=a(x)+(s*x+t)*y. Interpolation leaves two parameters s,t. Its norm,
a^2-(x^3+7)(s*x+t)^2, has the three fixed x roots; the residual cubic
must divide the squarefree polynomial of the other actual factor-base x's.
Three remainder equations are solved over Fp by a lexicographic Groebner
basis. Every returned point and final sum are independently verified.

The primary search covers five DISTINCT x coordinates, with x(R) outside
the factor base, and finite R. A complete MITM fallback handles exclusions,
primary misses, and time caps. Timings include unsuccessful fixed pairs.
This is an experimental coordinate solver, not a new ECDLP algorithm.
"""
import argparse
import itertools
import json
import random
import signal
import sys
from pathlib import Path
from time import perf_counter
from types import SimpleNamespace

import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.rings import ring

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'four_point_research' / 'vendor'))
from flint import nmod_poly
from secp256k1_mapping_lab import Curve
from new_research.orbit_relation_experiment import verify_relation, object_graph_bytes
from five_point_research.baseline.five_sum_baseline import (
    FiveBase, FiveSumIndex, load_fixtures, make_instance)


def scalar_poly(roots, p):
    out = [1]
    for z in roots:
        new = [0] * (len(out) + 1)
        for i, a in enumerate(out):
            new[i] = (new[i] - z*a) % p
            new[i+1] = (new[i+1] + a) % p
        out = new
    return out


def poly_mul(a, b, zero):
    out = [zero] * (len(a)+len(b)-1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            out[i+j] = out[i+j] + c*d
    return out


def divide_linear(a, z, zero):
    out = [zero] * (len(a)-1)
    out[-1] = a[-1]
    for j in range(len(a)-2, 0, -1):
        out[j-1] = a[j] + z*out[j]
    assert a[0] + z*out[0] == zero
    return out


def scalar_divide_linear(a, z, p):
    out = [0] * (len(a)-1)
    out[-1] = a[-1]
    for j in range(len(a)-2, 0, -1):
        out[j-1] = (a[j] + z*out[j]) % p
    assert (a[0]+z*out[0]) % p == 0
    return out


def eval_st(poly, sv, tv, p):
    return sum(int(c)*pow(sv, e[0], p)*pow(tv, e[1], p)
               for e, c in poly.to_dict().items()) % p


def eval_x(coeffs, x, p):
    out = 0
    for c in reversed(coeffs):
        out = (out*x+c) % p
    return out


def field_roots(poly, variable, p):
    q = sp.Poly(poly, variable, modulus=p)
    if q.is_zero:
        raise ValueError('Unconstrained finite-field variable')
    if q.degree() < 1:
        return []
    coeffs = [int(c) % p for c in reversed(q.all_coeffs())]
    return sorted(int(x) for x, _multiplicity in nmod_poly(coeffs, p).roots())


class PairTripleBaseline:
    """Complete reference: unordered pair table, streamed unordered triples.

    Includes repeated points and O as an intermediate sum. This simple
    affine baseline is deliberately labelled; the shared batched baseline
    is substituted if available when this script runs.
    """
    def __init__(self, base):
        self.base = base
        self.table = {}
        self.precompute_additions = 0
        for P, Q in itertools.combinations_with_replacement(base.points, 2):
            S = base.curve.add(P, Q)
            self.precompute_additions += 1
            self.table.setdefault(S, (P, Q))
        self.pair_count = len(self.table)

    def query(self, R):
        ec = self.base.curve
        trials = 0
        for P, Q, T in itertools.combinations_with_replacement(self.base.points, 3):
            trials += 1
            S = ec.add(ec.add(P, Q), T)
            complement = ec.add(R, ec.neg(S))
            if complement in self.table:
                witness = (P, Q, T) + self.table[complement]
                assert verify_relation(witness, R, self.base.p)
                return witness, {'triple_lookups': trials, 'curve_add_calls': 3*trials}
        return None, {'triple_lookups': trials, 'curve_add_calls': 3*trials}


class ConicFiveSum:
    def __init__(self, base, query_cap_seconds=10.0, allow_fixed_overlap=False):
        self.base = base
        self.p = base.p
        self.ring, self.s, self.t = ring('s,t', GF(self.p))
        self.variables = sp.symbols('s t')
        self.xs = sorted({P[0] for P in base.points})
        self.fixed_pair_count = sum(P[0] != Q[0]
            for P, Q in itertools.combinations(base.points, 2))
        self.membership_poly = scalar_poly(self.xs, self.p)
        self.query_cap_seconds = query_cap_seconds
        self.allow_fixed_overlap = allow_fixed_overlap
        self.fallback = FiveSumIndex(base, 'pair_table')

    def equations(self, P, Q, R):
        """Return a(x), residual cubic, and three remainder constraints."""
        p = self.p
        rg, s, t = self.ring, self.s, self.t
        fixed = (P, Q, (R[0], (-R[1]) % p))
        a = [rg.zero, rg.zero, rg.zero, rg.one]
        for j, (r, y) in enumerate(fixed):
            others = [fixed[k][0] for k in range(3) if k != j]
            l = scalar_poly(others, p)
            den = ((r-others[0])*(r-others[1])) % p
            value = (-r**3 - (s*r+t)*y) * pow(den, -1, p)
            for i in range(3):
                a[i] = a[i] + l[i]*value
        norm = poly_mul(a, a, rg.zero)
        b2 = poly_mul([t, s], [t, s], rg.zero)
        for i, z in enumerate(b2):
            norm[i] = norm[i] - 7*z
            norm[i+3] = norm[i+3] - z
        cubic = norm
        for r, _ in fixed:
            cubic = divide_linear(cubic, r, rg.zero)
        assert len(cubic) == 4 and cubic[3] == rg.one
        reduced_membership = self.membership_poly if self.allow_fixed_overlap else scalar_divide_linear(
            scalar_divide_linear(self.membership_poly, P[0], p), Q[0], p)
        remainder = [rg(c) for c in reduced_membership]
        for j in range(len(remainder)-1, 2, -1):
            leading = remainder[j]
            if leading:
                for k in range(3):
                    remainder[j-3+k] = remainder[j-3+k] - leading*cubic[k]
        return a, cubic, remainder[:3]

    def solve_pair(self, P, Q, R, stats):
        start = perf_counter()
        a, cubic, equations = self.equations(P, Q, R)
        exprs = [e.as_expr() for e in equations if e]
        stats['formation_seconds'] += perf_counter()-start
        stats['max_input_total_degree'] = max(stats['max_input_total_degree'],
            max((sum(e) for f in equations for e in f.to_dict()), default=0))
        start = perf_counter()
        basis = sp.groebner(exprs, *self.variables, modulus=self.p,
                            order='lex', method='buchberger')
        stats['groebner_seconds'] += perf_counter()-start
        stats['max_basis_size'] = max(stats['max_basis_size'], len(basis))
        if list(basis) == [1]:
            stats['unsatisfiable_pairs'] += 1
            return None
        start = perf_counter()
        sv, tv = self.variables
        univariates = [sp.Poly(e, tv, modulus=self.p) for e in basis
                       if e.free_symbols <= {tv} and e != 0]
        if not univariates:
            stats['nongeneric_systems'] += 1
            stats['extraction_seconds'] += perf_counter()-start
            return None
        univar = univariates[0]
        for f in univariates[1:]:
            univar = sp.gcd(univar, f)
        for t0 in field_roots(univar.as_expr(), tv, self.p):
            specialized = [sp.Poly(e.subs(tv, t0), sv, modulus=self.p) for e in basis]
            specialized = [f for f in specialized if not f.is_zero]
            if not specialized:
                stats['nongeneric_systems'] += 1
                continue
            f = specialized[0]
            for q in specialized[1:]:
                f = sp.gcd(f, q)
            for s0 in field_roots(f.as_expr(), sv, self.p):
                stats['parameter_solutions'] += 1
                cc = [eval_st(c, s0, t0, self.p) for c in cubic]
                roots = nmod_poly(cc, self.p).roots()
                if len(roots) != 3 or any(int(m) != 1 for _, m in roots):
                    stats['failed_lifts'] += 1
                    continue
                aa = [eval_st(c, s0, t0, self.p) for c in a]
                remaining = []
                for x0, _ in roots:
                    x = int(x0)
                    denominator = (s0*x+t0) % self.p
                    if not denominator:
                        if self.allow_fixed_overlap and x in (P[0], Q[0]):
                            fixed_point = P if x == P[0] else Q
                            T = self.base.curve.neg(fixed_point)
                            assert eval_x(aa, x, self.p) == 0
                            stats['zero_denominator_overlap_lifts'] += 1
                        else:
                            break
                    else:
                        y = -eval_x(aa, x, self.p)*pow(denominator, -1, self.p) % self.p
                        T = (x, y)
                    if T not in self.base.pointset:
                        break
                    remaining.append(T)
                if len(remaining) != 3:
                    stats['failed_lifts'] += 1
                    continue
                witness = (P, Q) + tuple(remaining)
                stats['extraction_seconds'] += perf_counter()-start
                verify_start = perf_counter()
                distinct_ok = (self.allow_fixed_overlap or len({T[0] for T in witness}) == 5)
                valid = distinct_ok and verify_relation(witness, R, self.p)
                stats['verification_seconds'] += perf_counter()-verify_start
                if valid:
                    stats['parameters'] = {'s': s0, 't': t0}
                    return witness
                stats['failed_lifts'] += 1
                start = perf_counter()
        stats['extraction_seconds'] += perf_counter()-start
        return None

    def query(self, R):
        begin = perf_counter()
        stats = {'fixed_pair_attempts': 0, 'unsatisfiable_pairs': 0,
                 'parameter_solutions': 0, 'failed_lifts': 0, 'nongeneric_systems': 0,
                 'zero_denominator_overlap_lifts': 0,
                 'formation_seconds': 0.0, 'groebner_seconds': 0.0,
                 'extraction_seconds': 0.0, 'verification_seconds': 0.0,
                 'fallback_seconds': 0.0, 'max_input_total_degree': 0,
                 'max_basis_size': 0, 'primary_status': 'exhausted',
                 'fallback_used': False, 'timed_out': False}
        witness = None
        if R is None or R[0] in self.xs or len(self.xs) < 5:
            stats['primary_status'] = 'excluded_degeneracy'
        else:
            def alarm_handler(_signum, _frame):
                raise TimeoutError('Conic query cap')
            previous = signal.signal(signal.SIGALRM, alarm_handler)
            signal.setitimer(signal.ITIMER_REAL, self.query_cap_seconds)
            try:
                for P, Q in itertools.combinations(self.base.points, 2):
                    if P[0] == Q[0]:
                        continue
                    stats['fixed_pair_attempts'] += 1
                    witness = self.solve_pair(P, Q, R, stats)
                    if witness is not None:
                        stats['primary_status'] = 'success'
                        break
            except TimeoutError:
                stats['primary_status'] = 'timeout'
                stats['timed_out'] = True
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                signal.signal(signal.SIGALRM, previous)
        stats['primary_seconds'] = perf_counter()-begin
        if witness is None:
            stats['fallback_used'] = True
            start = perf_counter()
            witness, fallback_stats = self.fallback.query(R)
            stats['fallback_seconds'] = perf_counter()-start
            stats['fallback'] = fallback_stats
        stats['total_seconds'] = perf_counter()-begin
        if witness:
            assert all(P in self.base.pointset for P in witness)
            assert verify_relation(witness, R, self.p)
        return witness, stats


def dickson_433_base():
    p = 433
    ec = Curve(p)
    xs = [73, 156, 159, 275, 304, 325]
    points = sorted(P for P in ec.affine_points() if P[0] in xs)
    return SimpleNamespace(p=p, n=397, G=(1, 21), curve=ec,
                           points=points, pointset=set(points), xs=xs,
                           negative_points=[ec.neg(P) for P in points])


def restricted_support(base):
    byx = {}
    for P in base.points:
        byx.setdefault(P[0], []).append(P)
    support = {}
    tuple_count = 0
    for xs in itertools.combinations(sorted(byx), 5):
        for points in itertools.product(*(byx[x] for x in xs)):
            R = None
            for P in points:
                R = base.curve.add(R, P)
            tuple_count += 1
            support.setdefault(R, points)
    return support, tuple_count


def run_case(base, count, seed, label, query_cap_seconds, targets=None):
    rng = random.Random(seed)
    # Uniform nonzero scalars are used ONLY by the harness for public targets.
    # The candidate receives R; no scalar or factor-base logarithm is supplied.
    scalar_harness = targets is None
    if targets is None:
        targets = [base.curve.mul(rng.randrange(1, base.n), base.G) for _ in range(count)]
    support, tuples = restricted_support(base)
    target_xs = {P[0] for P in base.points}
    generic_support = {R: W for R, W in support.items() if R is not None and R[0] not in target_xs}
    setup_start = perf_counter()
    candidate = ConicFiveSum(base, query_cap_seconds)
    candidate_setup = perf_counter()-setup_start
    setup_start = perf_counter()
    baseline = FiveSumIndex(base, 'pair_table')
    baseline_setup = perf_counter()-setup_start
    out = {'label': label, 'p': base.p, 'n': base.n, 'G': base.G,
           'B': base.points, 'M': len(base.points), 'distinct_x_count': len(target_xs),
           'target_seed': seed, 'target_distribution': 'fresh uniform nonzero group elements',
           'sampling': 'uniform scalar in harness only' if scalar_harness else 'shared coordinate-rejection stream',
           'candidate_setup_seconds': candidate_setup, 'baseline_setup_seconds': baseline_setup,
           'baseline_implementation': 'shared batched FiveSumIndex pair_table',
           'baseline_pair_table_entries': len(baseline.pair_table),
           'baseline_pair_table_bytes': baseline.retained_graph_bytes(),
           'candidate_fixed_pair_count': candidate.fixed_pair_count,
           'candidate_precomputed_membership_polynomials': 1,
           'candidate_membership_polynomial_bytes': object_graph_bytes(candidate.membership_poly),
           'distinct_x_five_tuples': tuples, 'distinct_x_reachable_targets': len(support),
           'generic_distinct_x_reachable_targets': len(generic_support), 'rows': []}
    for j, R in enumerate(targets):
        start = perf_counter()
        ref_witness, ref_stats = baseline.query(R)
        baseline_time = perf_counter()-start
        witness, stats = candidate.query(R)
        primary_expected = R in generic_support
        if not stats['timed_out']:
            assert (stats['primary_status'] == 'success') == primary_expected
        assert bool(witness) == bool(ref_witness)
        row = {'index': j, 'target': R, 'primary_expected_by_exhaustive_test_oracle': primary_expected,
               'baseline_seconds': baseline_time, 'baseline_stats': ref_stats,
               'candidate_stats': stats, 'candidate_witness': witness, 'baseline_witness': ref_witness}
        out['rows'].append(row)
        print(json.dumps({'case': label, 'index': j, 'primary': stats['primary_status'],
                          'pairs': stats['fixed_pair_attempts'],
                          'seconds': stats['total_seconds']}), flush=True)
    # Mechanism test is explicitly selected positive and excluded from uniform metrics.
    if generic_support:
        R = sorted(generic_support)[0]
        witness, stats = candidate.query(R)
        assert witness is not None and (stats['primary_status'] == 'success' or stats['timed_out'])
        out['selected_positive_mechanism_test'] = {'target': R, 'stats': stats, 'witness': witness,
            'selection': 'lexicographically first distinct-x reachable generic target; not uniform'}
    out['summary'] = {
        'uniform_queries': count,
        'primary_successes': sum(r['candidate_stats']['primary_status']=='success' for r in out['rows']),
        'primary_expected': sum(r['primary_expected_by_exhaustive_test_oracle'] for r in out['rows']),
        'fallback_calls': sum(r['candidate_stats']['fallback_used'] for r in out['rows']),
        'timeouts': sum(r['candidate_stats']['timed_out'] for r in out['rows']),
        'complete_successes': sum(r['candidate_witness'] is not None for r in out['rows']),
        'fixed_pair_attempts': sum(r['candidate_stats']['fixed_pair_attempts'] for r in out['rows']),
        'candidate_total_online_seconds': sum(r['candidate_stats']['total_seconds'] for r in out['rows']),
        'baseline_total_online_seconds': sum(r['baseline_seconds'] for r in out['rows']),
        'formation_seconds': sum(r['candidate_stats']['formation_seconds'] for r in out['rows']),
        'groebner_seconds': sum(r['candidate_stats']['groebner_seconds'] for r in out['rows']),
        'extraction_seconds': sum(r['candidate_stats']['extraction_seconds'] for r in out['rows'])}
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--queries', type=int, default=16)
    parser.add_argument('--cap', type=float, default=10.0)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('conic_five_sum_results.json'))
    args = parser.parse_args()
    shared_base, shared_targets, shared_corpus = make_instance(load_fixtures()[10], args.queries)
    cases = [('shared_10bit_auto', shared_base, shared_targets, shared_corpus['target_seed']),
             ('dickson7_p433', dickson_433_base(), None, 6172026+433)]
    results = {'method': 'two-fixed-point monic-cubic norm and remainder Groebner search',
               'restrictions': 'primary requires finite target outside B x-set and five distinct B x coordinates',
               'fallback': 'complete unordered pair table and streamed unordered triples, repetitions allowed',
               'solver': 'SymPy lexicographic Buchberger over Fp; FLINT univariate roots',
               'novelty_claim': False, 'private_scalar_recovery_claim': False, 'cases': []}
    for label, base, targets, seed in cases:
        result = run_case(base, args.queries, seed, label, args.cap, targets)
        results['cases'].append(result)
        args.output.write_text(json.dumps(results, indent=2)+'\n')
        print(json.dumps({'case': label, 'summary': result['summary']}), flush=True)


if __name__ == '__main__':
    main()
