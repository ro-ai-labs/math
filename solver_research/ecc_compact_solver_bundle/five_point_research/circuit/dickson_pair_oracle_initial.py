#!/usr/bin/env python3
"""Dickson-circuit translation oracle and a complete five-sum wrapper.

This explicitly evaluates the short Dickson circuit inside a quadratic
quotient algebra. It avoids building B+B, but does not assert cheap solving.
All setup, failed queries, and timeouts are recorded in the experiment.
"""
import argparse
import itertools
import json
from pathlib import Path
import random
import sys
from time import perf_counter

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'four_point_research/vendor'))
from flint import nmod_poly
from five_point_research.baseline.five_sum_baseline import FiveBase,load_fixtures
from new_research.orbit_relation_experiment import batch_add,verify_relation


def polynomial_dickson(d,p):
    x=nmod_poly([0,1],p)
    a,b=nmod_poly([2],p),x
    for bit in bin(d)[2:]:
        prod=a*b-x
        if bit=='0':a,b=a*a-2,prod
        else:a,b=prod,b*b-2
    return a


def product_tree(values,p):
    if not values:return nmod_poly([1],p)
    while len(values)>1:
        values=[values[i]*values[i+1] if i+1<len(values) else values[i]
                for i in range(0,len(values),2)]
    return values[0]


class QuadraticAlgebra:
    """Fp[X]/f, extended by Y²=X³+7. Elements are pairs (U,V)."""
    def __init__(self,f,p,counters):
        self.f=f;self.p=p;self.counters=counters
        self.zero=nmod_poly([],p)
        self.g=nmod_poly([7,0,0,1],p)%f

    def constant(self,c):return nmod_poly([c%self.p],self.p),self.zero
    def subtract(self,a,b):return (a[0]-b[0])%self.f,(a[1]-b[1])%self.f
    def subtract_constant(self,a,c):return (a[0]-c)%self.f,a[1]

    def multiply(self,a,b):
        self.counters['ring_multiplications']+=1
        u,v=a;w,z=b
        uw=u*w;vz=v*z
        cross=(u+v)*(w+z)-uw-vz
        return (uw+vz*self.g)%self.f,cross%self.f

    def dickson(self,t,d):
        a,b=self.constant(2),t
        for bit in bin(d)[2:]:
            prod=self.subtract(self.multiply(a,b),t)
            if bit=='0':a,b=self.subtract_constant(self.multiply(a,a),2),prod
            else:a,b=prod,self.subtract_constant(self.multiply(b,b),2)
        return a


class CircuitPairOracle:
    """No pair-sum table. The translated membership circuit is exact."""
    def __init__(self,base,leaf_degree=None):
        self.base=base;self.p=base.p
        self.by_x={P[0]:P for P in base.points}
        self.counters={'queries':0,'modulus_nodes_visited':0,'ring_multiplications':0,
                       'gcd_calls':0,'root_extractions':0,'exceptional_roots_removed':0}
        self.leaf_degree=leaf_degree
        if leaf_degree is None:
            dpoly=polynomial_dickson(base.d,self.p)
            self.nodes=[product_tree([dpoly-c for c in base.constants],self.p)]
        else:
            leaves=[]
            def split(d,c):
                if d%2==0 and d>leaf_degree:
                    s=pow((c+2)%self.p,(self.p+1)//4,self.p)
                    assert s*s%self.p==(c+2)%self.p and s!=0
                    split(d//2,s);split(d//2,-s%self.p)
                else:
                    leaves.append((d,c))
            for c in base.constants:split(base.d,c)
            self.nodes=[polynomial_dickson(d,self.p)-c for d,c in leaves]
        self.storage={'expanded_pair_sums':0,
                      'modulus_count':len(self.nodes),
                      'total_modulus_degree':sum(f.degree() for f in self.nodes),
                      'max_modulus_degree':max(f.degree() for f in self.nodes),
                      'stored_modulus_coefficients':sum(len(f) for f in self.nodes)}

    def query(self,target):
        self.counters['queries']+=1
        if target is None:
            point=self.base.points[0]
            return point,self.base.curve.neg(point)
        r,s=target
        # If x(P)=x(R), P=R leaves O (not in B); P=-R leaves 2R.
        if r in self.by_x:
            twice=self.base.curve.add(target,target)
            if twice in self.base.pointset:
                return self.base.curve.neg(target),twice
        p=self.p
        x=nmod_poly([0,1],p)
        for original in self.nodes:
            self.counters['modulus_nodes_visited']+=1
            f=original
            if int(f(r))==0:
                f,remainder=divmod(f,x-r)
                assert remainder.is_zero()
                self.counters['exceptional_roots_removed']+=1
            if f.degree()==0:continue
            denominator=(x-r)**2
            gcd,inverse,_=denominator.xgcd(f)
            assert gcd.degree()==0 and int(gcd[0])==1
            inverse%=f
            a=(r*x*(x+r)+14)%f
            translation=(a*inverse%f,(2*s)*inverse%f)
            ring=QuadraticAlgebra(f,p,self.counters)
            value=ring.dickson(translation,self.base.d)
            condition=ring.constant(1)
            for c in self.base.constants:
                condition=ring.multiply(condition,ring.subtract_constant(value,c))
            u,v=condition
            norm=(u*u-ring.g*v*v)%f
            divisor=f.gcd(norm)
            self.counters['gcd_calls']+=1
            if divisor.degree()==0:continue
            self.counters['root_extractions']+=1
            for root,_ in divisor.roots():
                coordinate=int(root)
                # With a nonzero rational target and completely split fibers,
                # the translation equation excludes non-lifting x values.
                assert coordinate in self.by_x
                representative=self.by_x[coordinate]
                for point in (representative,self.base.curve.neg(representative)):
                    remaining=self.base.curve.add(target,self.base.curve.neg(point))
                    if remaining in self.base.pointset:return point,remaining
            raise AssertionError('A nonconstant norm gcd did not lift to B+B')
        return None


class PairTableOracle:
    def __init__(self,base):
        self.base=base;self.table={};self.counters={'queries':0}
        for i,P in enumerate(base.points):
            sums=batch_add(base.curve,P,base.points[i:])
            for Q,S in zip(base.points[i:],sums):self.table.setdefault(S,(P,Q))
        self.storage={'stored_pair_sums':len(self.table)}

    def query(self,target):
        self.counters['queries']+=1
        return self.table.get(target)


class PointScanOracle:
    def __init__(self,base):
        self.base=base;self.counters={'queries':0,'group_additions':0}
        self.storage={'stored_pair_sums':0,'stored_base_points':len(base.points)}

    def query(self,target):
        self.counters['queries']+=1
        for start in range(0,len(self.base.points),32):
            points=self.base.points[start:start+32]
            negatives=self.base.negative_points[start:start+32]
            remainders=batch_add(self.base.curve,target,negatives)
            self.counters['group_additions']+=len(points)
            for P,Q in zip(points,remainders):
                if Q in self.base.pointset:return P,Q
        return None


def five_query(base,oracle,target,timeout):
    """Same unordered outer-triple traversal for every pair oracle."""
    started=perf_counter();outer=0;additions=0
    # B is sign-closed: a direct 3-sum witness can be padded by P+(-P).
    # We deliberately use the same complete traversal for all implementations.
    for i,P in enumerate(base.points):
        r1=base.curve.add(target,base.curve.neg(P));additions+=1
        for j in range(i,len(base.points)):
            Q=base.points[j]
            r2=base.curve.add(r1,base.curve.neg(Q));additions+=1
            for k in range(j,len(base.points)):
                if perf_counter()-started>=timeout:
                    return None,{'status':'timeout','outer_triples':outer,'outer_group_additions':additions,
                                 'seconds':perf_counter()-started}
                T=base.points[k]
                residual=base.curve.add(r2,base.curve.neg(T));additions+=1;outer+=1
                pair=oracle.query(residual)
                if pair is not None:
                    witness=(P,Q,T)+pair
                    assert all(point in base.pointset for point in witness)
                    assert verify_relation(witness,target,base.p)
                    return witness,{'status':'found','outer_triples':outer,'outer_group_additions':additions,
                                    'seconds':perf_counter()-started}
    return None,{'status':'absent','outer_triples':outer,'outer_group_additions':additions,
                 'seconds':perf_counter()-started}


def correctness(base):
    truth=PairTableOracle(base)
    candidates=[CircuitPairOracle(base),CircuitPairOracle(base,leaf_degree=2)]
    target=None
    for _ in range(base.n):
        expected=truth.query(target)
        for candidate in candidates:
            witness=candidate.query(target)
            assert (witness is None)==(expected is None)
            if witness is not None:
                assert all(P in base.pointset for P in witness)
                assert verify_relation(witness,target,base.p)
        target=base.curve.add(target,base.G)
    assert target is None
    return {'group_targets_checked_per_candidate':base.n,'candidates':2,'errors':0,
            'pair_sums':len(truth.table),'candidate_counters':[o.counters for o in candidates]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,nargs='+',default=[10,14,18])
    parser.add_argument('--targets',type=int,default=4)
    parser.add_argument('--timeout',type=float,default=2.0)
    parser.add_argument('--output',default='dickson_pair_oracle_results.json')
    args=parser.parse_args()
    fixtures=load_fixtures();output={'status':'executed short-circuit translation candidate; no full-size recovery',
        'target_objective':'one five-point witness; repetitions allowed',
        'backend_note':'circuit uses native FLINT polynomial arithmetic; outer point arithmetic is Python',
        'methods':{},'cases':[]}
    destination=Path(__file__).with_name(args.output)
    for bits in args.bits:
        base_start=perf_counter();base=FiveBase.auto(fixtures[bits]);base_time=perf_counter()-base_start
        rng=random.Random(base.p+271)
        targets=[base.sample_point(rng) for _ in range(args.targets)]
        builders={'pair_table':lambda:PairTableOracle(base),'point_scan':lambda:PointScanOracle(base),
                  'circuit_global':lambda:CircuitPairOracle(base),
                  'circuit_subfibers':lambda:CircuitPairOracle(base,leaf_degree=2)}
        rows={};truth=None
        for name,builder in builders.items():
            started=perf_counter();oracle=builder();setup=perf_counter()-started
            queries=[];flags=[]
            for target in targets:
                witness,stats=five_query(base,oracle,target,args.timeout)
                queries.append(stats);flags.append(witness is not None)
            if truth is None:
                assert all(r['status']!='timeout' for r in queries)
                truth=flags
            for expected,found,row in zip(truth,flags,queries):
                if row['status']!='timeout':assert expected==found
            rows[name]={'setup_seconds':setup,'query_seconds':sum(r['seconds'] for r in queries),
                        'found':sum(flags),'timeouts':sum(r['status']=='timeout' for r in queries),
                        'queries':queries,'counters':oracle.counters,'storage':oracle.storage}
        control=correctness(base) if base.n<1100 else None
        row={'fixture':base.fixture,'M':len(base.points),'d':base.d,'fibers':len(base.constants),
             'coordinate_roots':len(base.coordinate_roots),'common_base_setup_seconds':base_time,
             'targets':targets,'timeout_per_target_seconds':args.timeout,'methods':rows,
             'complete_pair_oracle_control':control}
        output['cases'].append(row)
        destination.write_text(json.dumps(output,indent=2)+'\n')
        print(json.dumps({'bits':bits,'M':len(base.points),'d':base.d,
                          'methods':{name:{k:r[k] for k in ['setup_seconds','query_seconds','found','timeouts']}
                                     for name,r in rows.items()},'control':control}),flush=True)
    print('Saved '+str(destination),flush=True)


if __name__=='__main__':main()
