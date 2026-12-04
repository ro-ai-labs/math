#!/usr/bin/env python3
"""Four-input solving of the compact quintic Dickson circuit.

No endpoint choices or parameter values are supplied to the solver. The
inline encoding retains native term sharing without named auxiliary wires.
The expanded_remainder control symbolically expands the five output
polynomials on small instances, permitting algebraic cancellation before
translation. Neither mode is scalar extraction.
"""
import argparse
import json
import multiprocessing as mp
import os
from pathlib import Path
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
GPL = ROOT/'five_point_research/vendor_gpl'
if GPL.exists():sys.path.insert(0,str(GPL))
os.environ.setdefault('SYMPY_GROUND_TYPES','python')
import cvc5
from cvc5.pythonic import FiniteFieldElem,FiniteFieldSort,FiniteFieldVal,SolverFor,sat
from five_point_research.quintic.quintic_circuit import build_quintic_circuit,evaluate_circuit,eval_poly
from five_point_research.baseline.five_sum_baseline import dickson
from new_research.orbit_relation_experiment import verify_relation


def build_terms(circuit,mode,variables,field):
    p=circuit['p'];dag=circuit['dag']
    value=lambda k:FiniteFieldVal(k%p,field)
    if mode=='inline':
        terms=[]
        for node in dag.nodes:
            kind=node[0]
            if kind=='constant':term=value(node[1])
            elif kind=='input':term=variables[node[1]]
            elif kind=='multiply':term=terms[node[1]]*terms[node[2]]
            elif kind=='linear':
                term=value(node[1])
                for wire,coefficient in node[2]:term=term+value(coefficient)*terms[wire]
            else:raise ValueError(kind)
            terms.append(term)
        return [terms[i] for i in circuit['outputs']['membership_remainder']],{}
    if mode!='expanded_remainder':raise ValueError(mode)
    from sympy.polys.domains import GF
    from sympy.polys.rings import ring
    rg,*inputs=ring('a2,a1,s,t',GF(p))
    polynomials=[]
    for node in dag.nodes:
        kind=node[0]
        if kind=='constant':poly=rg(node[1])
        elif kind=='input':poly=inputs[node[1]]
        elif kind=='multiply':poly=polynomials[node[1]]*polynomials[node[2]]
        else:
            poly=rg(node[1])
            for wire,coefficient in node[2]:poly=poly+coefficient*polynomials[wire]
        polynomials.append(poly)
    outputs=[polynomials[i] for i in circuit['outputs']['membership_remainder']]
    terms=[]
    for poly in outputs:
        term=value(0)
        for powers,coefficient in poly.to_dict().items():
            product=value(int(coefficient))
            for variable,power in zip(variables,powers):
                for _ in range(power):product=product*variable
            term=term+product
        terms.append(term)
    return terms,{'expanded_total_degree':max((sum(e) for f in outputs for e in f.to_dict()),default=0),
                 'expanded_output_terms':[len(f) for f in outputs]}


def lift_and_verify(circuit,parameters,points):
    p=circuit['p'];target=circuit['target']
    output,_=evaluate_circuit(circuit,parameters)
    assert output['membership_remainder']==[0]*5
    assert output['norm_linear_division_remainder']==0
    aa=[output['a0'],parameters[1],parameters[0],1]
    cc=output['quintic'];s,t=parameters[2:]
    allowed={tuple(P) for P in points}
    roots=[x for x in sorted({P[0] for P in allowed}) if eval_poly(cc,x,p)==0]
    assert len(roots)==5
    witness=[]
    for x in roots:
        denominator=(s*x+t)%p
        assert denominator
        y=-eval_poly(aa,x,p)*pow(denominator,-1,p)%p
        point=(x,y)
        assert point in allowed
        assert (y*y-x*x*x-7)%p==0
        assert dickson(x,circuit['d'],p) in circuit['fiber_constants']
        witness.append(point)
    assert verify_relation(witness,target,p)
    return witness,cc


def worker(connection,spec,mode,backend,timeout):
    try:
        started=perf_counter()
        p=spec['p'];target=tuple(spec['target'])
        assert dickson(target[0],spec['d'],p) not in spec['constants']
        circuit=build_quintic_circuit(p,target,spec['d'],spec['constants'])
        circuit_built=perf_counter()
        field=FiniteFieldSort(p)
        variables=[FiniteFieldElem(name,field) for name in ('a2','a1','s','t')]
        expressions,extra=build_terms(circuit,mode,variables,field)
        solver=SolverFor('QF_FF')
        solver.set('produce-models',True)
        solver.set('tlimit-per',max(1,int(timeout*1000)))
        if backend!='default':solver.set('ff-solver',backend)
        zero=FiniteFieldVal(0,field)
        for expression in expressions:solver.add(expression==zero)
        built=perf_counter();status=solver.check();solved=perf_counter()
        result={'status':str(status),'encoding':mode,'backend':backend,
                'declared_input_variables':4,'named_auxiliary_variables':0,'equations':5,
                'raw_membership_degree':spec['d']*len(spec['constants']),
                'circuit_nodes':len(circuit['dag'].nodes),
                'circuit_build_seconds':circuit_built-started,
                'native_expression_build_seconds':built-circuit_built,
                'solve_seconds':solved-built,'witness_hints':False,**extra}
        if str(status)=='unknown':result['reason_unknown']=str(solver.reason_unknown())
        if status==sat:
            model=solver.model()
            parameters=[model[v].as_long()%p for v in variables]
            witness,coefficients=lift_and_verify(circuit,parameters,spec['points'])
            result.update(parameters=parameters,witness=witness,quintic_coefficients=coefficients,
                          original_group_sum_verified=True)
        result['lifting_verification_seconds']=perf_counter()-solved
        result['total_seconds']=perf_counter()-started
        connection.send(result)
    except Exception as error:
        connection.send({'status':'error','error':repr(error),'encoding':mode,'backend':backend})
    finally:connection.close()


def solve(spec,mode='inline',backend='split',timeout=3.0):
    read,write=mp.Pipe(duplex=False)
    process=mp.Process(target=worker,args=(write,spec,mode,backend,timeout))
    started=perf_counter();process.start();write.close();process.join(timeout+0.5)
    if process.is_alive():
        process.terminate();process.join()
        result={'status':'timeout','timeout_seconds':timeout,'external_cap_seconds':timeout+0.5,
                'encoding':mode,'backend':backend}
    elif read.poll():result=read.recv()
    else:result={'status':'worker_exit','exitcode':process.exitcode,'encoding':mode,'backend':backend}
    read.close()
    return {**result,'wall_seconds':perf_counter()-started}


def old_specs():
    records=json.loads((ROOT/'five_point_research/divisor/native_conic_benchmark_inputs.json').read_text())
    selected=[r for r in records if r['kind']=='selected_positive' or r['kind']=='uniform' and r['index'] in (0,1)]
    out=[]
    for record in selected:
        p=record['system']['p']
        spec={'p':p,'d':4 if p==823 else 7,'constants':[687,60] if p==823 else [94],
              'target':record['system']['target'],'points':record['base']['points']}
        assert dickson(spec['target'][0],spec['d'],p) not in spec['constants']
        out.append({'label':record['label'],'kind':record['kind'],'index':record['index'],
                    'expected_primary_status':record['expected_primary_status'],'spec':spec})
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timeout',type=float,default=3.0)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('inline_quintic_results.json'))
    args=parser.parse_args()
    results={'scope':'unknown-parameter toy point decomposition only','cvc5_version':cvc5.__version__,
             'distribution':'cvc5-gpl','target_selection':'unchanged first two uniform targets per fixture plus labelled previous positive controls',
             'solver_input_policy':'Only p,target,d,constants determine assertions; points are used only after solving for witness validation.',
             'cases':[]}
    for record in old_specs():
        for mode in ('inline','expanded_remainder'):
            for backend in ('default','split'):
                outcome=solve(record['spec'],mode,backend,args.timeout)
                if outcome['status'] in ('sat','unsat'):assert outcome['status']==record['expected_primary_status']
                row={**record,**outcome};results['cases'].append(row)
                args.output.write_text(json.dumps(results,indent=2)+'\n')
                print(json.dumps({key:row[key] for key in ('label','kind','index','encoding','backend','status','wall_seconds')}),flush=True)


if __name__=='__main__':main()
