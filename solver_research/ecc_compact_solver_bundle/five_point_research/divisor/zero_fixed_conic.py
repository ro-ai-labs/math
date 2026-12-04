#!/usr/bin/env python3
"""Global conic five-sum solver with no fixed factor-base points.

Four parameters (a2,a1,s,t) remain after imposing f(-R)=0. The quintic
C=(a^2-(X^3+7)b^2)/(X-x(R)) must divide the actual x-membership polynomial.
Its five remainder coefficients are solved simultaneously. Primary domain:
finite R, x(R) outside B, five distinct summand x values. Complete shared
five-sum MITM fallback handles exclusions, negatives, and timed-out solves.

Public export: zero_fixed_system(p,target,x_values), encode_system(system).
Parameter order is always (a2,a1,s,t); coefficient arrays are ascending in X.
"""
import argparse
import json
import signal
import sys
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.rings import ring

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'four_point_research'/'vendor'))
from flint import nmod_poly
from five_point_research.divisor.conic_five_sum import (
    poly_mul, divide_linear, scalar_poly, field_roots, eval_x,
    dickson_433_base, restricted_support, verify_relation)
from five_point_research.baseline.five_sum_baseline import FiveBase, FiveSumIndex, load_fixtures


def zero_fixed_system(p, target, x_values):
    """Form the exact four-parameter, five-equation expanded system.

    No B point is fixed and no pair/triple enumeration occurs here. x_values
    must be distinct actual factor-base x coordinates and exclude x(target).
    Objects in the returned dictionary retain SymPy's finite-field ring.
    Use encode_system for portable coefficient/exponent data.
    """
    r,y = target
    xs = sorted(set(x_values))
    if r in xs or len(xs)<5:
        raise ValueError('Primary chart requires target x outside B and at least five B x values')
    rg,a2,a1,s,t = ring('a2,a1,s,t',GF(p))
    a0 = -r**3-a2*r*r-a1*r+(s*r+t)*y
    a = [a0,a1,a2,rg.one]
    norm = poly_mul(a,a,rg.zero)
    b2 = poly_mul([t,s],[t,s],rg.zero)
    for i,c in enumerate(b2):
        norm[i] = norm[i]-7*c
        norm[i+3] = norm[i+3]-c
    quintic = divide_linear(norm,r,rg.zero)
    assert len(quintic)==6 and quintic[5]==rg.one
    remainder = [rg(c) for c in scalar_poly(xs,p)]
    for j in range(len(remainder)-1,4,-1):
        leading = remainder[j]
        if leading:
            for k in range(5):
                remainder[j-5+k] = remainder[j-5+k]-leading*quintic[k]
    equations = remainder[:5]
    return {'p':p,'target':target,'x_values':xs,'ring':rg,
            'ring_variables':(a2,a1,s,t),'variables':sp.symbols('a2 a1 s t'),
            'a_coefficients':a,'quintic_coefficients':quintic,'equations':equations,
            'input_total_degree':max((sum(e) for f in equations for e in f.to_dict()),default=0)}


def encode_system(system):
    p = system['p']
    def encode(poly):
        return [{'exponents':list(e),'coefficient':int(c)%p}
                for e,c in sorted(poly.to_dict().items())]
    return {'p':p,'target':system['target'],'x_values':system['x_values'],
            'variables':['a2','a1','s','t'],'coefficient_order':'ascending powers of X',
            'input_total_degree':system['input_total_degree'],
            'a_coefficients':[encode(f) for f in system['a_coefficients']],
            'quintic_coefficients':[encode(f) for f in system['quintic_coefficients']],
            'equations':[encode(f) for f in system['equations']]}


def evaluate(poly, values, p):
    out = 0
    for powers,c in poly.to_dict().items():
        term = int(c)
        for value,power in zip(values,powers):
            term = term*pow(value,power,p)%p
        out = (out+term)%p
    return out


def lift_zero_fixed(system, parameter_values, pointset):
    """Independently recover and verify five B points from four parameters.

    This public helper does not construct an index or enumerate B tuples.
    Returns a five-point tuple or None. parameter_values is ordered
    (a2,a1,s,t), and pointset contains actual affine curve points.
    """
    p=system['p']
    values=tuple(int(x)%p for x in parameter_values)
    if len(values)!=4:raise ValueError('Expected four parameters')
    if any(evaluate(f,values,p) for f in system['equations']):return None
    aa=[evaluate(c,values,p) for c in system['a_coefficients']]
    cc=[evaluate(c,values,p) for c in system['quintic_coefficients']]
    roots=nmod_poly(cc,p).roots()
    if len(roots)!=5 or any(int(m)!=1 for _,m in roots):return None
    s,t=values[2:]
    points=[]
    for root,_ in roots:
        x=int(root);den=(s*x+t)%p
        if not den:return None
        point=(x,-eval_x(aa,x,p)*pow(den,-1,p)%p)
        if point not in pointset:return None
        points.append(point)
    if not verify_relation(points,system['target'],p):return None
    return tuple(points)


class ZeroFixedConic:
    def __init__(self,base,cap_seconds=3.0):
        self.base=base
        self.xs=sorted({P[0] for P in base.points})
        self.cap_seconds=cap_seconds
        self.fallback=FiveSumIndex(base,'pair_table')

    def lift(self,system,values,R,stats):
        p=self.base.p
        aa=[evaluate(c,values,p) for c in system['a_coefficients']]
        cc=[evaluate(c,values,p) for c in system['quintic_coefficients']]
        roots=nmod_poly(cc,p).roots()
        if len(roots)!=5 or any(int(m)!=1 for _,m in roots):
            stats['failed_lifts']+=1
            return None
        s,t=values[2:]
        points=[]
        for root,_ in roots:
            x=int(root);den=(s*x+t)%p
            if not den:
                stats['failed_lifts']+=1
                return None
            point=(x,-eval_x(aa,x,p)*pow(den,-1,p)%p)
            if point not in self.base.pointset:
                stats['failed_lifts']+=1
                return None
            points.append(point)
        start=perf_counter()
        valid=verify_relation(points,R,p)
        stats['verification_seconds']+=perf_counter()-start
        if not valid:
            stats['failed_lifts']+=1
            return None
        stats['parameters']=dict(zip(('a2','a1','s','t'),values))
        stats['quintic_coefficients']=cc
        return tuple(points)

    def solve(self,R,stats):
        start=perf_counter()
        system=zero_fixed_system(self.base.p,R,self.xs)
        exprs=[f.as_expr() for f in system['equations'] if f]
        stats['formation_seconds']=perf_counter()-start
        stats['input_total_degree']=system['input_total_degree']
        stats['input_equations']=len(exprs)
        start=perf_counter()
        basis=sp.groebner(exprs,*system['variables'],modulus=self.base.p,
                          order='lex',method='buchberger')
        stats['groebner_seconds']=perf_counter()-start
        stats['basis_size']=len(basis)
        if list(basis)==[1]:
            stats['primary_status']='unsatisfiable'
            return None
        start=perf_counter()
        variables=system['variables']
        def walk(j,assigned):
            if j<0:
                values=tuple(int(assigned[v]) for v in variables)
                assert all(evaluate(f,values,self.base.p)==0 for f in system['equations'])
                stats['parameter_leaves']+=1
                return self.lift(system,values,R,stats)
            variable=variables[j]
            polys=[]
            for e in basis:
                sub=e.subs(assigned)
                if sub.free_symbols<={variable}:
                    q=sp.Poly(sub,variable,modulus=self.base.p)
                    if not q.is_zero:polys.append(q)
            if not polys:
                stats['nongeneric_specializations']+=1
                return None
            f=polys[0]
            for q in polys[1:]:f=sp.gcd(f,q)
            for value in field_roots(f.as_expr(),variable,self.base.p):
                result=walk(j-1,{**assigned,variable:value})
                if result is not None:return result
            return None
        witness=walk(3,{})
        stats['extraction_seconds']=perf_counter()-start
        stats['primary_status']=('success' if witness is not None else
            'incomplete_specialization' if stats['nongeneric_specializations'] else
            'no_rational_solution')
        return witness

    def query(self,R):
        begin=perf_counter()
        stats={'primary_status':'pending','timed_out':False,'fallback_used':False,
               'outer_B_point_trials':0,'input_variables':4,'input_equations':5,
               'input_total_degree':None,'formation_seconds':0.0,'groebner_seconds':0.0,
               'extraction_seconds':0.0,'verification_seconds':0.0,'fallback_seconds':0.0,
               'parameter_leaves':0,'failed_lifts':0,'nongeneric_specializations':0}
        witness=None
        if R is None or R[0] in self.xs or len(self.xs)<5:
            stats['primary_status']='excluded_degeneracy'
        else:
            def timeout(_signum,_frame):raise TimeoutError('Global conic query cap')
            previous=signal.signal(signal.SIGALRM,timeout)
            signal.setitimer(signal.ITIMER_REAL,self.cap_seconds)
            try:witness=self.solve(R,stats)
            except TimeoutError:
                stats['primary_status']='timeout';stats['timed_out']=True
            finally:
                signal.setitimer(signal.ITIMER_REAL,0)
                signal.signal(signal.SIGALRM,previous)
        stats['primary_seconds']=perf_counter()-begin
        if witness is None:
            stats['fallback_used']=True
            start=perf_counter();witness,fallback_stats=self.fallback.query(R)
            stats['fallback_seconds']=perf_counter()-start
            stats['fallback']=fallback_stats
        stats['total_seconds']=perf_counter()-begin
        if witness is not None:
            assert all(P in self.base.pointset for P in witness)
            assert verify_relation(witness,R,self.base.p)
        return witness,stats


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--queries',type=int,default=6)
    parser.add_argument('--cap',type=float,default=3.0)
    args=parser.parse_args()
    old=json.loads(Path(__file__).with_name('conic_five_sum_results.json').read_text())
    cases=[FiveBase.auto(load_fixtures()[10]),dickson_433_base()]
    output={'method':'zero-fixed-B-point global conic, quintic remainder',
            'primary_domain':'finite target outside B x-set; five distinct summand x coordinates',
            'solver':'SymPy lexicographic Buchberger; FLINT univariate roots',
            'target_selection':'first existing uniform targets, unconditioned; separately labelled selected positive',
            'cap_seconds':args.cap,'cases':[]}
    exported=[]
    for base,reference in zip(cases,old['cases']):
        support,_=restricted_support(base)
        xs={P[0] for P in base.points}
        support={R:W for R,W in support.items() if R is not None and R[0] not in xs}
        start=perf_counter();candidate=ZeroFixedConic(base,args.cap)
        setup=perf_counter()-start
        baseline=FiveSumIndex(base,'pair_table')
        case={'label':reference['label'],'p':base.p,'n':base.n,'M':len(base.points),
              'candidate_setup_seconds':setup,'generic_primary_support':len(support),'rows':[]}
        targets=[('uniform',r['index'],tuple(r['target'])) for r in reference['rows'][:args.queries]]
        targets.append(('selected_positive',None,sorted(support)[0]))
        for kind,index,R in targets:
            start=perf_counter();ref_witness,ref_stats=baseline.query(R)
            reftime=perf_counter()-start
            witness,stats=candidate.query(R)
            assert bool(witness)==bool(ref_witness)
            if not stats['timed_out'] and not stats['nongeneric_specializations']:
                assert (stats['primary_status']=='success')==(R in support)
            row={'kind':kind,'index':index,'target':R,'primary_expected':R in support,
                 'candidate':stats,'witness':witness,'baseline_seconds':reftime,'baseline_stats':ref_stats}
            case['rows'].append(row)
            print(json.dumps({'case':case['label'],'kind':kind,'index':index,
                             'primary':stats['primary_status'],'seconds':stats['total_seconds']}),flush=True)
            if kind=='selected_positive' or index==0:
                exported.append({'label':case['label'],'kind':kind,
                    'system':encode_system(zero_fixed_system(base.p,R,xs))})
        uniform=[r for r in case['rows'] if r['kind']=='uniform']
        case['summary']={'uniform_queries':len(uniform),
            'primary_successes':sum(r['candidate']['primary_status']=='success' for r in uniform),
            'primary_expected':sum(r['primary_expected'] for r in uniform),
            'timeouts':sum(r['candidate']['timed_out'] for r in uniform),
            'complete_successes':sum(r['witness'] is not None for r in uniform),
            'candidate_seconds':sum(r['candidate']['total_seconds'] for r in uniform),
            'baseline_seconds':sum(r['baseline_seconds'] for r in uniform)}
        output['cases'].append(case)
        Path(__file__).with_name('zero_fixed_conic_results.json').write_text(json.dumps(output,indent=2)+'\n')
        Path(__file__).with_name('zero_fixed_systems.json').write_text(json.dumps(exported,indent=2)+'\n')
        print(json.dumps({'case':case['label'],'summary':case['summary']}),flush=True)


if __name__=='__main__':main()
