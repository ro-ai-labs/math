#!/usr/bin/env python3
"""Unknown-input finite-field solving of the compact quintic circuit.

Two gate encodings and an optional redundant fiber-occupancy trace constraint.
Solver inputs are exactly p,R,d,constants. Point lists and expected answers
are used only outside the solver as benchmark validation. No scalar task.
"""
import argparse
from collections import Counter
import json
import multiprocessing as mp
import os
from pathlib import Path
import sys
from time import perf_counter

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'five_point_research/vendor_gpl'))
sys.path.insert(0,str(ROOT/'four_point_research/vendor'))
os.environ.setdefault('SYMPY_GROUND_TYPES','python')
import cvc5
from cvc5.pythonic import FiniteFieldElem,FiniteFieldSort,FiniteFieldVal,SolverFor,Or,sat
from flint import nmod_poly
from five_point_research.quintic.quintic_circuit import (
    build_quintic_circuit,evaluate_circuit,QuinticResidueRing,eval_poly)
from five_point_research.baseline.five_sum_baseline import dickson
from new_research.orbit_relation_experiment import verify_relation


def trace_wire(circuit):
    """Newton sums for the trace of multiplication by D_d(X) modulo C."""
    dag=circuit['dag'];q=circuit['outputs']['quintic']
    ring=QuinticResidueRing(dag,q[:5])
    w=ring.dickson(circuit['d'])
    sums=[dag.constant(5)]
    for k in range(1,5):
        terms=[(q[5-k],-k)]
        for j in range(1,k):
            terms.append((dag.multiply(q[5-j],sums[k-j]),-1))
        sums.append(dag.linear(terms))
    terms=[(w[0],5)]+[(dag.multiply(w[j],sums[j]),1) for j in range(1,5)]
    return dag.linear(terms)


def reachable_nodes(nodes,outputs):
    active=set();todo=list(outputs)
    while todo:
        index=todo.pop()
        if index in active:continue
        active.add(index);node=nodes[index]
        if node[0]=='multiply':todo.extend(node[1:])
        elif node[0]=='linear':todo.extend(w for w,_ in node[2])
    return active


def lift_and_verify(circuit,parameters):
    """Factor only the returned quintic; no point-base table is used here."""
    p=circuit['p'];target=circuit['target']
    out,_=evaluate_circuit(circuit,parameters)
    assert out['membership_remainder']==[0]*5
    assert out['norm_linear_division_remainder']==0
    cc=out['quintic'];assert eval_poly(cc,target[0],p)!=0
    roots=nmod_poly(cc,p).roots()
    assert len(roots)==5 and all(int(m)==1 for _,m in roots)
    aa=[out['a0'],parameters[1],parameters[0],1];s,t=parameters[2:]
    points=[]
    for root,_ in roots:
        x=int(root);den=(s*x+t)%p;assert den
        y=-eval_poly(aa,x,p)*pow(den,-1,p)%p
        assert (y*y-x*x*x-7)%p==0
        assert dickson(x,circuit['d'],p) in circuit['fiber_constants']
        points.append((x,y))
    assert verify_relation(points,target,p)
    return points,cc


def worker(connection,spec,encoding,backend,timeout,add_trace):
    try:
        started=perf_counter();p=spec['p'];target=tuple(spec['target'])
        assert p<2**64,'This bounded solver uses FLINT word-size quintic factoring.'
        assert dickson(target[0],spec['d'],p) not in spec['constants']
        circuit=build_quintic_circuit(p,target,spec['d'],spec['constants'])
        dag=circuit['dag'];outputs=circuit['outputs']['membership_remainder']
        trace=None;allowed_traces=None
        if add_trace:
            constants=spec['constants'];assert len(constants)<=2
            trace=trace_wire(circuit)
            allowed_traces=([5*constants[0]%p] if len(constants)==1 else
                sorted({(m*constants[0]+(5-m)*constants[1])%p for m in range(6)}))
        active=reachable_nodes(dag.nodes,outputs+([] if trace is None else [trace]))
        # Always declare the four genuine inputs, including any algebraically unused one.
        field=FiniteFieldSort(p);value=lambda k:FiniteFieldVal(k%p,field)
        inputs=[FiniteFieldElem(name,field) for name in ('a2','a1','s','t')]
        solver=SolverFor('QF_FF');solver.set('produce-models',True)
        solver.set('tlimit-per',max(1,int(timeout*1000)))
        if backend!='default':solver.set('ff-solver',backend)
        terms={};named=Counter();equations=0
        for index,node in enumerate(dag.nodes):
            if index not in active:continue
            kind=node[0]
            if kind=='constant':expression=value(node[1])
            elif kind=='input':expression=inputs[node[1]]
            elif kind=='multiply':expression=terms[node[1]]*terms[node[2]]
            else:
                expression=value(node[1])
                for wire,coefficient in node[2]:expression=expression+value(coefficient)*terms[wire]
            if kind=='multiply' or (kind=='linear' and encoding=='all_gates'):
                symbolic=FiniteFieldElem('wire_'+str(index),field)
                solver.add(symbolic==expression);equations+=1;named[kind]+=1
                terms[index]=symbolic
            else:terms[index]=expression
        for index in outputs:solver.add(terms[index]==value(0));equations+=1
        if trace is not None:
            solver.add(Or(*[terms[trace]==value(t) for t in allowed_traces]))
        built=perf_counter();status=solver.check();solved=perf_counter()
        result={'status':str(status),'encoding':encoding,'backend':backend,
                'trace_constraint':add_trace,'allowed_traces':allowed_traces,
                'primary_variables':4,'named_auxiliary_variables':sum(named.values()),
                'named_variable_types':dict(named),'equations':equations,
                'trace_disjunctions':int(add_trace),'active_graph_nodes':len(active),
                'full_graph_nodes':len(dag.nodes),'raw_membership_degree':spec['d']*len(spec['constants']),
                'build_seconds':built-started,'solve_seconds':solved-built,'witness_hints':False,
                'solver_input_keys':sorted(spec),'norm_remainder_assertion':'omitted algebraic identity'}
        if str(status)=='unknown':
            try:result['reason_unknown']=str(solver.reason_unknown())
            except Exception as error:result['reason_unknown']='unavailable: '+repr(error)
        if status==sat:
            model=solver.model();parameters=[model[v].as_long()%p for v in inputs]
            points,cc=lift_and_verify(circuit,parameters)
            result.update(parameters=parameters,witness=points,quintic_coefficients=cc,
                          original_group_sum_verified=True)
        result['lifting_verification_seconds']=perf_counter()-solved
        result['total_seconds']=perf_counter()-started
        connection.send(result)
    except Exception as error:
        connection.send({'status':'error','error':repr(error)})
    finally:connection.close()


def solve(spec,encoding='products_only',backend='split',timeout=2.0,add_trace=False):
    assert set(spec)=={'p','target','d','constants'}
    assert encoding in ('all_gates','products_only')
    read,write=mp.Pipe(duplex=False)
    process=mp.Process(target=worker,args=(write,spec,encoding,backend,timeout,add_trace))
    started=perf_counter();process.start();write.close();process.join(timeout+0.5)
    if process.is_alive():
        process.terminate();process.join()
        result={'status':'timeout','timeout_seconds':timeout,'external_cap_seconds':timeout+0.5}
    elif read.poll():result=read.recv()
    else:result={'status':'worker_exit','exitcode':process.exitcode}
    read.close()
    return {**result,'wall_seconds':perf_counter()-started,'encoding':encoding,
            'backend':backend,'trace_constraint':add_trace}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus',type=Path,default=ROOT/'compact_solver_research/baseline/compact_solver_corpus.json')
    parser.add_argument('--output',type=Path,default=ROOT/'compact_solver_research/named_initial_results.json')
    parser.add_argument('--timeout',type=float,default=2.0)
    parser.add_argument('--mode',choices=('initial','matched','trace'),default='initial')
    args=parser.parse_args();corpus=json.loads(args.corpus.read_text())
    result={'method':'unknown-input compact quintic DAG, native named gates',
            'cvc5_version':cvc5.__version__,'scope':'generic five-distinct-x point decomposition only',
            'solver_inputs':'p,target,d,constants only; no base list, root list or expected outcome',
            'timing_caveat':'single bounded samples; other agents may run concurrently',
            'mode':args.mode,'cases':[]}
    for case in corpus['cases']:
        if args.mode in ('initial','trace') and case['p'] not in (823,433):continue
        for target in case['targets']:
            if args.mode in ('initial','trace') and target['kind']=='uniform' and target['index']!=0:continue
            spec={k:case[k] for k in ('p','d','constants')};spec['target']=target['target']
            encodings=('all_gates','products_only') if args.mode=='initial' else ('products_only',)
            backends=('default','split') if args.mode=='initial' else ('split',)
            for encoding in encodings:
                for backend in backends:
                    outcome=solve(spec,encoding,backend,args.timeout,args.mode=='trace')
                    row={'target_id':target['id'],'kind':target['kind'],'p':case['p'],
                         'M':case['M'],'target':target['target'],
                         'expected_primary_status':target['expected_primary_status'],**outcome}
                    if row['status'] in ('sat','unsat'):
                        assert row['status']==target['expected_primary_status']
                        row['agrees_with_independent_oracle']=True
                    if row['status']=='sat':
                        assert all(tuple(P) in {tuple(Q) for Q in case['points']} for P in row['witness'])
                        row['actual_base_verified_outside_solver']=True
                    result['cases'].append(row)
                    args.output.write_text(json.dumps(result,indent=2)+'\n')
                    print(json.dumps({k:row[k] for k in ('target_id','encoding','backend','trace_constraint','status','wall_seconds')}),flush=True)


if __name__=='__main__':main()
