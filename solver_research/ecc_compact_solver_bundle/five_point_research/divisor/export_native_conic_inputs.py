#!/usr/bin/env python3
"""Export existing uniform target prefixes and labelled positive controls.

Expected statuses and MITM witnesses are benchmark metadata only. The native
solver receives solely each record's `system` object, with no witness hints.
"""
import json
from pathlib import Path
import sys
from time import perf_counter

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from five_point_research.divisor.zero_fixed_conic import zero_fixed_system,encode_system
from five_point_research.divisor.conic_five_sum import dickson_433_base,restricted_support,verify_relation
from five_point_research.baseline.five_sum_baseline import FiveBase,FiveSumIndex,load_fixtures


def main():
    location=Path(__file__).resolve().parent
    previous=json.loads((location/'zero_fixed_conic_results.json').read_text())
    records=[]
    for case in previous['cases']:
        start=perf_counter()
        base=(FiveBase.auto(load_fixtures()[10]) if case['p']==823 else dickson_433_base())
        common_setup=perf_counter()-start
        xs=sorted({P[0] for P in base.points})
        start=perf_counter();support,tuple_count=restricted_support(base)
        primary_support={R for R in support if R is not None and R[0] not in xs}
        oracle_seconds=perf_counter()-start
        start=perf_counter();baseline=FiveSumIndex(base,'pair_table')
        baseline_setup=perf_counter()-start
        rows=case['rows']
        assert len(rows)==7
        assert [r['index'] for r in rows if r['kind']=='uniform']==list(range(6))
        assert sum(r['kind']=='selected_positive' for r in rows)==1
        for row in rows:
            target=tuple(row['target'])
            assert target[0] not in xs
            start=perf_counter();system=zero_fixed_system(base.p,target,xs)
            formation_seconds=perf_counter()-start
            start=perf_counter();encoded=encode_system(system)
            encoding_seconds=perf_counter()-start
            start=perf_counter();witness,baseline_stats=baseline.query(target)
            query_seconds=perf_counter()-start
            if witness is not None:assert verify_relation(witness,target,base.p)
            assert bool(witness)==bool(row['witness'])
            expected='sat' if target in primary_support else 'unsat'
            assert (expected=='sat')==row['primary_expected']
            record={'label':case['label'],'kind':row['kind'],'index':row['index'],
                'target_selection':'unchanged target from zero_fixed_conic_results.json',
                'system':encoded,
                'formation_seconds':formation_seconds,'encoding_seconds':encoding_seconds,
                'expected_primary_status':expected,
                'expected_complete_success':witness is not None,
                'primary_domain':'finite target outside B x-set; five distinct summand x values',
                'base':{'p':base.p,'n':base.n,'G':base.G,'points':base.points,'x_values':xs,'M':len(base.points)},
                'common_base_setup_seconds':common_setup,
                'baseline_setup_seconds':baseline_setup,
                'setup_times_shared_across_fixture_records':True,
                'baseline':{'method':'FiveSumIndex pair_table, same actual B',
                    'query_seconds':query_seconds,'timing_samples':1,'stats':baseline_stats,
                    'complete_success':witness is not None,'witness':witness,
                    'pair_table_entries':len(baseline.pair_table),
                    'retained_index_graph_bytes':baseline.retained_graph_bytes()},
                'test_oracle':{'method':'exhaustive distinct-x five-tuple group sums',
                    'tuple_count':tuple_count,'generic_primary_support_size':len(primary_support),
                    'seconds':oracle_seconds,'excluded_from_candidate_timing':True,
                    'not_supplied_to_solver':True},
                'original_sympy_status':row['candidate']['primary_status'],
                'original_sympy_primary_seconds':row['candidate']['primary_seconds'],
                'solver_input_policy':'Only system is passed to the solver; all other keys are benchmark metadata.'}
            records.append(record)
    assert len(records)==14
    output=location/'native_conic_benchmark_inputs.json'
    output.write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps({'output':str(output),'records':len(records),
        'uniform_records':sum(r['kind']=='uniform' for r in records),
        'positive_controls':sum(r['kind']=='selected_positive' for r in records),
        'expected_primary_sat':sum(r['expected_primary_status']=='sat' for r in records),
        'expected_complete_positives':sum(r['expected_complete_success'] for r in records),
        'formation_seconds':sum(r['formation_seconds'] for r in records),
        'baseline_query_seconds':sum(r['baseline']['query_seconds'] for r in records)}))


if __name__=='__main__':main()
