#!/usr/bin/env python3
"""Finite-field polynomial checks for the quadratic-character trace lemma.

No equation solving or scalar recovery. Given five distinct known field
elements, compare an exponent/quotient/Newton trace against an independently
enumerated square set. The membership data is a finite polynomial fixture.
"""
import itertools
import json
from math import comb
from pathlib import Path
import random
from time import perf_counter

ROOT=Path(__file__).resolve().parents[1]


def polynomial_from_roots(roots,p):
    out=[1]
    for root in roots:
        next_out=[0]*(len(out)+1)
        for i,v in enumerate(out):
            next_out[i]=(next_out[i]-root*v)%p
            next_out[i+1]=(next_out[i+1]+v)%p
        out=next_out
    return out


def multiply_mod(left,right,quintic,p):
    out=[0]*9
    for i,a in enumerate(left):
        for j,b in enumerate(right):out[i+j]=(out[i+j]+a*b)%p
    for degree in range(8,4,-1):
        leading=out[degree]
        for j in range(5):out[degree-5+j]=(out[degree-5+j]-leading*quintic[j])%p
    return out[:5]


def power_mod(base,exponent,quintic,p):
    out=[1,0,0,0,0]
    while exponent:
        if exponent&1:out=multiply_mod(out,base,quintic,p)
        exponent//=2
        if exponent:base=multiply_mod(base,base,quintic,p)
    return out


def newton_trace(residue,quintic,p):
    sums=[5]
    for k in range(1,5):
        sums.append((-k*quintic[5-k]-sum(quintic[5-j]*sums[k-j]
                     for j in range(1,k)))%p)
    return sum(a*b for a,b in zip(residue,sums))%p


def check_roots(roots,p,squares):
    assert len(roots)==len(set(roots))==5 and p>5
    values=[(x*x*x+7)%p for x in roots]
    assert all(values),'Lemma assumes no zero curve-polynomial values.'
    nonlifting=sum(value not in squares for value in values)
    quintic=polynomial_from_roots(roots,p)
    character=power_mod([7,0,0,1,0],(p-1)//2,quintic,p)
    trace=newton_trace(character,quintic,p)
    assert trace==(5-2*nonlifting)%p
    assert (trace==5)==(nonlifting==0)
    assert (character==[1,0,0,0,0])==(nonlifting==0)
    return {'trace':trace,'nonlifting':nonlifting,'accepted':trace==5}


def main(output_path=None):
    started=perf_counter()
    corpus=json.loads((ROOT/'compact_solver_research/baseline/compact_solver_corpus.json').read_text())
    result={'statement':'C divides H and Tr((X^3+7)^((p-1)/2) mod C)=5 iff C selects five lifting roots',
            'assumptions':'p>5, H split squarefree, no H root annuls X^3+7, monic degree-five divisor C',
            'scope':'known root-subset arithmetic only; no unknown-parameter solve',
            'cases':[],'failures':0}
    for case in corpus['cases']:
        p=case['p'];roots=case['raw_roots'];squares={y*y%p for y in range(1,p)}
        actual=[x for x in roots if (x*x*x+7)%p in squares]
        assert actual==sorted(case['valid_x'])
        total=comb(len(roots),5)
        if total<=1000:
            subsets=list(itertools.combinations(roots,5));selection='all five-root subsets'
        else:
            rng=random.Random(p+20261204);chosen=set()
            while len(chosen)<64:chosen.add(tuple(sorted(rng.sample(roots,5))))
            chosen.update(itertools.islice(itertools.combinations(actual,5),8))
            subsets=sorted(chosen);selection='64 seeded raw subsets plus first eight all-lifting subsets'
        outcomes=[check_roots(xs,p,squares) for xs in subsets]
        row={'p':p,'raw_roots':len(roots),'lifting_roots':len(actual),
             'selection':selection,'subsets_checked':len(subsets),
             'all_possible_five_root_subsets':total,'accepted_all_lifting':sum(x['accepted'] for x in outcomes),
             'rejected_with_nonlifting_roots':sum(not x['accepted'] for x in outcomes),
             'nonlifting_histogram':{str(k):sum(x['nonlifting']==k for x in outcomes) for k in range(6)}}
        if total<=1000:assert row['accepted_all_lifting']==comb(len(actual),5)
        result['cases'].append(row)
    result['subsets_checked']=sum(c['subsets_checked'] for c in result['cases'])
    result['elapsed_seconds']=perf_counter()-started
    destination=(Path(output_path) if output_path is not None else
                 Path(__file__).with_name('quadratic_character_trace_results.json'))
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
