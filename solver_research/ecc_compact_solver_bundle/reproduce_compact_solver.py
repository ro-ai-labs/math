#!/usr/bin/env python3
"""Bounded replay of the mathematical trace checks and two compact toy solves."""
import json
import os
from pathlib import Path
import platform
import sys
from time import perf_counter

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
os.environ.setdefault('SYMPY_GROUND_TYPES','python')


def main():
    started=perf_counter()
    from compact_solver_research.quadratic_character_trace import main as trace_checks
    from compact_solver_research.named_quintic_solver import solve
    destination=ROOT/'quadratic_character_trace_replay.json'
    trace_checks(output_path=destination)
    trace_result=json.loads(destination.read_text())
    assert trace_result['subsets_checked']==941 and trace_result['failures']==0
    corpus=json.loads((ROOT/'compact_solver_research/baseline/compact_solver_corpus.json').read_text())
    rows=[]
    for p,expected in ((823,'unsat'),(433,'sat')):
        case=next(c for c in corpus['cases'] if c['p']==p)
        target=case['targets'][0]
        spec={k:case[k] for k in ('p','d','constants')};spec['target']=target['target']
        result=solve(spec,encoding='products_only',backend='split',timeout=3.0)
        assert result['status']==expected,result
        if expected=='sat':
            assert all(tuple(P) in {tuple(Q) for Q in case['points']} for P in result['witness'])
        rows.append({'p':p,'target':target['target'],**result})
    result={'python':platform.python_version(),'scope':'finite polynomial trace identity and two unknown-input toy point decompositions',
            'trace_subsets_checked':trace_result['subsets_checked'],'trace_failures':0,
            'compact_solver_checks':rows,'elapsed_seconds':perf_counter()-started}
    out=ROOT/'compact_solver_reproduction_results.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
