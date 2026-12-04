#!/usr/bin/env python3
"""One-pass inline/split solve on the independently fixed shared corpus."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from time import perf_counter

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from compact_solver_research.alternative.inline_quintic_solver import solve


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timeout',type=float,default=2.0)
    parser.add_argument('--input',type=Path,default=ROOT/'compact_solver_research/baseline/compact_solver_corpus.json')
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('compact_inline_matched_results.json'))
    parser.add_argument('--resume',action='store_true')
    args=parser.parse_args()
    corpus=json.loads(args.input.read_text())
    result={'method':'fully inlined compact quintic raw-Dickson DAG, four declared original variables',
            'encoding':'inline','backend':'split','distribution':'cvc5-gpl1.4.2',
            'timeout_seconds':args.timeout,'external_cap_seconds':args.timeout+.5,
            'scope':'unknown-parameter point decomposition in the H(r)!=0 distinct-x chart',
            'timing_conditions':'One pass per target in a shared workspace; other agents may run CPU work concurrently. Timings are not isolated performance measurements.',
            'solver_input_policy':'Only p,target,d,constants determine assertions; points are used only after SAT to lift and independently verify the relation. Expected outcomes are compared outside solve.',
            'cases':[],'aggregates':[]}
    if args.resume:
        result=json.loads(args.output.read_text())
        assert result['timeout_seconds']==args.timeout
        result['aggregates']=[]
        result['resume_provenance']='First pass saved 14 completed rows; the next UNKNOWN result could not serialize a cvc5 enum. After converting that enum to text, the remaining 8 targets were resumed. One additional unresolved invocation of p8467_uniform_0 was not retained and is excluded from row timing aggregates.'
        result['additional_unretained_unresolved_invocations']=1
    previous={row['id']:row for row in result['cases']}
    started=perf_counter()
    for case in corpus['cases']:
        rows=[]
        for target in case['targets']:
            if target['id'] in previous:
                rows.append(previous[target['id']])
                continue
            spec={'p':case['p'],'target':target['target'],'d':case['d'],
                  'constants':case['constants'],'points':case['points']}
            outcome=solve(spec,mode='inline',backend='split',timeout=args.timeout)
            row={'p':case['p'],'d':case['d'],'fiber_count':len(case['constants']),
                 'base_size':len(case['points']),'target':target['target'],
                 'id':target['id'],'kind':target['kind'],'index':target['index'],
                 'expected_primary_status':target['expected_primary_status'],
                 'baseline':target['baseline'],**outcome}
            if outcome['status'] in ('sat','unsat'):
                assert outcome['status']==target['expected_primary_status'],row
                row['matches_independent_primary_oracle']=True
            elif outcome['status']=='unknown':
                row.setdefault('reason_unknown','unavailable')
            rows.append(row);result['cases'].append(row)
            args.output.write_text(json.dumps(result,indent=2)+'\n')
            print(json.dumps({key:row[key] for key in ('p','id','status','wall_seconds')}),flush=True)
        result['aggregates'].append({'p':case['p'],'d':case['d'],'fiber_count':len(case['constants']),
            'targets':len(rows),'statuses':dict(Counter(row['status'] for row in rows)),
            'uniform_statuses':dict(Counter(row['status'] for row in rows if row['kind']=='uniform')),
            'wall_seconds':sum(row['wall_seconds'] for row in rows)})
    result['last_invocation_elapsed_seconds']=perf_counter()-started
    result['all_statuses']=dict(Counter(row['status'] for row in result['cases']))
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result['aggregates'],indent=2))


if __name__=='__main__':main()
