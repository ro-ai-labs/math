#!/usr/bin/env python3
"""Bounded extension allowing residual cubic roots to overlap fixed points.

This raises the polynomial degree but expands primary coverage. The residual
triple still has three distinct x values. The first fixed pair has distinct x.
Uniform target prefixes are reused; a complete five-sum fallback is timed.
"""
import itertools
import json
from pathlib import Path
from time import perf_counter
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from five_point_research.divisor.conic_five_sum import (
    ConicFiveSum, FiveSumIndex, dickson_433_base, verify_relation)


def support(base):
    pairs = [base.curve.add(P,Q) for P,Q in itertools.combinations(base.points,2) if P[0]!=Q[0]]
    triples = [base.curve.add(base.curve.add(P,Q),T)
        for P,Q,T in itertools.combinations(base.points,3) if len({P[0],Q[0],T[0]})==3]
    xs = {P[0] for P in base.points}
    return {R for A in pairs for T in triples
        if (R:=base.curve.add(A,T)) is not None and R[0] not in xs}


def main():
    from five_point_research.baseline.five_sum_baseline import FiveBase,load_fixtures
    previous = json.loads(Path(__file__).with_name('conic_five_sum_results.json').read_text())
    bases = [FiveBase.auto(load_fixtures()[10]), dickson_433_base()]
    output = {'method': 'two-fixed-point conic; residual cubic divides full x-membership polynomial',
        'remaining_restrictions': 'finite target outside B x-set; fixed pair distinct x; residual triple distinct x',
        'target_selection': 'first six uniform targets from already completed strict experiment, without conditioning',
        'cap_seconds_per_query': 2.0, 'cases': []}
    for base, old in zip(bases,previous['cases']):
        expected = support(base)
        start = perf_counter(); candidate = ConicFiveSum(base,2.0,allow_fixed_overlap=True)
        setup = perf_counter()-start
        baseline = FiveSumIndex(base,'pair_table')
        case = {'label':old['label'],'p':base.p,'n':base.n,'M':len(base.points),
                'generic_primary_reachable_targets':len(expected),
                'candidate_setup_seconds':setup,'rows':[]}
        for row in old['rows'][:6]:
            R = tuple(row['target'])
            start = perf_counter(); reference,refstats=baseline.query(R)
            reftime = perf_counter()-start
            witness,stats = candidate.query(R)
            assert bool(reference)==bool(witness)
            if not stats['timed_out']:
                assert (stats['primary_status']=='success')==(R in expected)
            if witness is not None:
                assert verify_relation(witness,R,base.p)
            result = {'index':row['index'],'target':R,'primary_expected':R in expected,
                      'candidate':stats,'witness':witness,'baseline_seconds':reftime,'baseline_stats':refstats}
            case['rows'].append(result)
            print(json.dumps({'case':case['label'],'index':row['index'],'primary':stats['primary_status'],
                             'pairs':stats['fixed_pair_attempts'],'seconds':stats['total_seconds']}),flush=True)
        case['summary'] = {'queries':len(case['rows']),
            'primary_successes':sum(r['candidate']['primary_status']=='success' for r in case['rows']),
            'primary_expected':sum(r['primary_expected'] for r in case['rows']),
            'complete_successes':sum(r['witness'] is not None for r in case['rows']),
            'timeouts':sum(r['candidate']['timed_out'] for r in case['rows']),
            'fixed_pair_attempts':sum(r['candidate']['fixed_pair_attempts'] for r in case['rows']),
            'candidate_seconds':sum(r['candidate']['total_seconds'] for r in case['rows']),
            'baseline_seconds':sum(r['baseline_seconds'] for r in case['rows']),
            'max_degree':max(r['candidate']['max_input_total_degree'] for r in case['rows'])}
        output['cases'].append(case)
        Path(__file__).with_name('conic_overlap_probe_results.json').write_text(json.dumps(output,indent=2)+'\n')
        print(json.dumps(case['summary']),flush=True)


if __name__ == '__main__':main()
