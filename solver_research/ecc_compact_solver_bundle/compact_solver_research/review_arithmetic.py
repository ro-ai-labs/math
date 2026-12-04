#!/usr/bin/env python3
"""Independent numeric review of quotient arithmetic; never solves inputs."""
import json
from pathlib import Path
import random
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from five_point_research.quintic.quintic_circuit import build_quintic_circuit


def add(a,b,p):
    n=max(len(a),len(b))
    return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(n)]


def mul(a,b,p):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%p
    return out


def rem(a,c,p):
    a=[x%p for x in a]
    for k in range(len(a)-1,len(c)-2,-1):
        x=a[k]*pow(c[-1],-1,p)%p
        for j,y in enumerate(c):a[k-len(c)+1+j]=(a[k-len(c)+1+j]-x*y)%p
    return (a[:len(c)-1]+[0]*(len(c)-1))[:len(c)-1]


def matrix_dickson(d,c,p):
    """Trace of [[X,-1],[1,0]]**d in the quotient ring."""
    def mm(a,b):
        return [[rem(add(mul(a[i][0],b[0][j],p),mul(a[i][1],b[1][j],p),p),c,p)
                 for j in range(2)] for i in range(2)]
    result=[[[1],[0]],[[0],[1]]]
    base=[[[0,1],[-1]],[[1],[0]]]
    while d:
        if d&1:result=mm(result,base)
        base=mm(base,base);d//=2
    return rem(add(result[0][0],result[1][1],p),c,p)


def eval_dag(nodes,parameters,p):
    values=[]
    for node in nodes:
        kind=node[0]
        if kind=='constant':value=node[1]
        elif kind=='input':value=parameters[node[1]]
        elif kind=='multiply':value=values[node[1]]*values[node[2]]
        else:value=node[1]+sum(k*values[j] for j,k in node[2])
        values.append(value%p)
    return values


def trace_newton(w,c,p):
    sums=[5]
    for k in range(1,5):
        sums.append((-sum(c[5-j]*sums[k-j] for j in range(1,k))-k*c[5-k])%p)
    return sum(a*b for a,b in zip(w,sums))%p


def trace_matrix(w,c,p):
    return sum(rem([0]*j+w,c,p)[j] for j in range(5))%p


def point_add(a,b,p):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u and (y+v)%p==0:return None
    numerator,denominator=(3*x*x,2*y) if a==b else (v-y,u-x)
    slope=numerator*pow(denominator%p,p-2,p)%p
    xx=(slope*slope-x-u)%p
    return xx,(slope*(x-xx)-y)%p


def main():
    saved=json.loads((ROOT/'five_point_research/quintic/quintic_circuit_results.json').read_text())
    rng=random.Random(20261204)
    results=[]
    for case in saved['cases']:
        p=case['p'];r,y=case['target_sum'];d=case['d'];constants=case['fiber_constants']
        circuit=build_quintic_circuit(p,(r,y),d,constants)
        samples=[('known_positive',case['parameters']),('known_perturbation',case['negative_control']['parameters'])]
        samples += [('random_arithmetic',[rng.randrange(p) for _ in range(4)]) for _ in range(8)]
        for kind,parameters in samples:
            a2,a1,s,t=parameters
            a0=(y*(s*r+t)-r**3-a2*r*r-a1*r)%p
            a=[a0,a1,a2,1]
            norm=add(mul(a,a,p),[-z%p for z in mul([7,0,0,1],mul([t,s],[t,s],p),p)],p)
            c=[0]*6;c[5]=1
            for j in range(5,0,-1):c[j-1]=(norm[j]+r*c[j])%p
            assert (norm[0]+r*c[0])%p==0
            values=eval_dag(circuit['dag'].nodes,parameters,p)
            assert [values[i] for i in circuit['outputs']['quintic']]==c
            w=matrix_dickson(d,c,p)
            expected=[1]
            for constant in constants:
                factor=w.copy();factor[0]=(factor[0]-constant)%p
                expected=rem(mul(expected,factor,p),c,p)
            actual=[values[i] for i in circuit['outputs']['membership_remainder']]
            assert actual==expected
            assert trace_newton(w,c,p)==trace_matrix(w,c,p)
            if kind=='known_positive':
                assert expected==[0]*5
                curve_sum=None
                expected_trace=0
                for point in case['points']:
                    x,yy=point
                    assert (yy*yy-x**3-7)%p==0
                    curve_sum=point_add(curve_sum,tuple(point),p)
                    single=matrix_dickson(d,[-x%p,1],p)[0]
                    assert single in constants
                    expected_trace=(expected_trace+single)%p
                assert curve_sum==(r,y)
                assert trace_newton(w,c,p)==expected_trace
            elif kind=='known_perturbation':assert any(expected)
        results.append({'p':p,'d':d,'fiber_count':len(constants),'assignments_checked':len(samples),
                        'dag_vs_matrix_quotient_checks':len(samples),
                        'newton_vs_multiplication_trace_checks':len(samples),
                        'known_positive_sum_verified':True,'known_perturbation_rejected':True})
    out={'scope':'Arithmetic and saved known-assignment review only; no unknown-input solving',
         'cases':results,'assignments_checked':sum(r['assignments_checked'] for r in results),'failures':0}
    destination=Path(__file__).with_name('review_arithmetic_results.json')
    destination.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
