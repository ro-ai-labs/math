#!/usr/bin/env python3
"""Dickson-fiber point fixtures and complete five-sum MITM baselines.

Public API: FiveBase(fixture,d,fiber_parameters), FiveBase.auto(fixture),
FiveSumIndex(base,mode='pair_table'|'triple_table',chunk_size=64).
"""
import argparse
import gc
import itertools
import json
import math
from pathlib import Path
import random
from statistics import median
import sys
from time import perf_counter

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from sympy import divisors,factorint
from secp256k1_mapping_lab import Curve
from new_research.orbit_relation_experiment import batch_add,verify_add,verify_relation,object_graph_bytes


def pair_mul(a,b,p):
    return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)


def pair_pow(a,k,p):
    out=(1,0)
    while k:
        if k&1:out=pair_mul(out,a,p)
        a=pair_mul(a,a,p);k>>=1
    return out


def torus_element(s,p):
    inv=pow((s*s+1)%p,-1,p)
    return ((s*s-1)*inv%p,2*s*inv%p)


def dickson(x,d,p):
    a,b=2,x%p
    for bit in bin(d)[2:]:
        prod=(a*b-x)%p
        if bit=='0':a,b=(a*a-2)%p,prod
        else:a,b=prod,(b*b-2)%p
    return a


def kernel_generator(p,d):
    assert (p+1)%d==0
    factors=list(factorint(d))
    for s in range(2,min(p,1000)):
        z=pair_pow(torus_element(s,p),(p+1)//d,p)
        if pair_pow(z,d,p)==(1,0) and all(pair_pow(z,d//q,p)!=(1,0) for q in factors):
            return z
    raise ValueError('Could not construct required exact-order kernel')


def fiber_data(p,d,s,zeta):
    t0=torus_element(s,p)
    image=pair_pow(t0,d,p)
    c=2*image[0]%p
    if c in (2,p-2):return None
    roots=set();t=t0
    for _ in range(d):
        roots.add(2*t[0]%p)
        t=pair_mul(t,zeta,p)
    assert t==t0 and len(roots)==d
    assert all(dickson(x,d,p)==c for x in roots)
    points=[]
    for x in sorted(roots):
        rhs=(x*x*x+7)%p
        y=pow(rhs,(p+1)//4,p)
        if y*y%p==rhs:
            assert y!=0
            y=min(y,p-y)
            points.extend(((x,y),(x,p-y)))
    return {'s':s,'c':c,'coordinate_roots':sorted(roots),'points':points,
            'coordinate_count':len(roots),'curve_point_count':len(points)}


class FiveBase:
    """An actual sign-closed E(Fp) factor base, built without scalar labels."""
    def __init__(self,fixture,d,fiber_parameters):
        self.fixture=fixture
        self.p=fixture['p'];self.n=fixture['n'];self.G=tuple(fixture['G'])
        self.curve=Curve(self.p)
        self.d=int(d)
        assert self.p%4==3 and self.d>=2 and (self.p+1)%self.d==0
        self.fiber_parameters=list(fiber_parameters)
        self.kernel=kernel_generator(self.p,self.d)
        self.fibers=[fiber_data(self.p,self.d,s,self.kernel) for s in self.fiber_parameters]
        assert self.fibers and all(f is not None for f in self.fibers)
        self.constants=[f['c'] for f in self.fibers]
        self.cs=self.constants
        assert len(set(self.constants))==len(self.constants)
        coordinates=[x for f in self.fibers for x in f['coordinate_roots']]
        assert len(set(coordinates))==len(coordinates)
        allpoints={tuple(P) for f in self.fibers for P in f['points']}
        self.reps=sorted(P for P in allpoints if P[1]<self.p-P[1])
        self.points=[];self.labels={}
        for j,P in enumerate(self.reps):
            opposite=self.curve.neg(P)
            self.points.extend((P,opposite))
            self.labels[P]=(j,1)
            self.labels[opposite]=(j,self.n-1)
        self.pointset=set(self.points)
        self.negative_points=[self.curve.neg(P) for P in self.points]
        self.coordinate_roots=sorted(coordinates)
        assert self.pointset==allpoints
        self.selection={}

    @classmethod
    def auto(cls,fixture):
        p,n=fixture['p'],fixture['n']
        target=(120*n)**0.2
        choices=[int(d) for d in divisors(p+1) if 4<=d<=min(256,math.ceil(2*target))]
        best=None;considered=[]
        for d in choices:
            zeta=kernel_generator(p,d)
            cs=set();ss=[];count=0
            for s in range(2,min(p,2000)):
                f=fiber_data(p,d,s,zeta)
                if f is None or f['c'] in cs:continue
                cs.add(f['c']);ss.append(s);count+=f['curve_point_count']
                score=(abs(count-target),len(ss),d)
                candidate=(score,d,list(ss),count)
                if count>0 and (best is None or score<best[0]):best=candidate
                if len(ss)>=12 or count>2*target:break
            considered.append(d)
        if best is None:raise ValueError('No nonempty candidate factor base')
        _,d,parameters,count=best
        base=cls(fixture,d,parameters)
        assert len(base.points)==count
        base.selection={'target_point_count':target,'divisors_considered':considered,
                        'criterion':'closest actual B size, then fewer fibers, then smaller d',
                        'max_fibers_considered':12,'minimum_d':4}
        return base

    def sample_point(self,rng):
        while True:
            x=rng.randrange(self.p)
            rhs=(x*x*x+7)%self.p
            y=pow(rhs,(self.p+1)//4,self.p)
            if y*y%self.p==rhs:
                assert y!=0
                return (x,y if rng.randrange(2) else self.p-y)

    def metadata(self):
        return {'fixture':self.fixture,'d':self.d,'fiber_parameters':self.fiber_parameters,
            'constants':self.constants,'coordinate_roots':self.coordinate_roots,
            'points':self.points,'M':len(self.points),'sign_representatives':self.reps,
            'per_fiber_counts':[{'s':f['s'],'c':f['c'],'coordinate_count':f['coordinate_count'],
                                'curve_point_count':f['curve_point_count']} for f in self.fibers],
            'selection':self.selection,'point_generation':'norm-one traces and y-lifts; no scalar generation'}


def load_fixtures():
    location=ROOT/'new_research'/'baseline_design'
    fixtures=[]
    for name in ('curve_fixtures.json','large_curve_fixtures.json'):
        fixtures.extend(json.loads((location/name).read_text()))
    out={}
    for f in fixtures:out.setdefault(f['group_bits'],f)
    return out


def triple_residual_batches(base,target,chunk_size=64,stats=None):
    """Yield (index triples, residual points R-Pi-Pj-Pk), i<=j<=k.

    Shared complete outer search for a pair-sum oracle. The stats dict is
    updated for actual arithmetic already computed, including unused values
    in a final batch when the caller finds an early solution.
    """
    if stats is None:stats={}
    stats.setdefault('addition_calls',0);stats.setdefault('batches',0)
    M=len(base.points)
    first=batch_add(base.curve,target,base.negative_points)
    stats['addition_calls']+=M;stats['batches']+=1
    for i,first_residual in enumerate(first):
        seconds=batch_add(base.curve,first_residual,base.negative_points[i:])
        stats['addition_calls']+=M-i;stats['batches']+=1
        for offset,second_residual in enumerate(seconds):
            j=i+offset
            for start in range(j,M,chunk_size):
                negatives=base.negative_points[start:start+chunk_size]
                residuals=batch_add(base.curve,second_residual,negatives)
                stats['addition_calls']+=len(negatives);stats['batches']+=1
                triples=[(i,j,k) for k in range(start,start+len(negatives))]
                yield triples,residuals


class FiveSumIndex:
    """Complete 2+3 meet-in-the-middle tradeoffs on an identical actual B.

    pair_table: O(M²) index, complete online unordered-triple search.
    triple_table: O(M³) index, complete online distinct pair-sum search.
    No separate three-summand shortcut is used by either method.
    """
    def __init__(self,base,mode='pair_table',chunk_size=64):
        if mode not in ('pair_table','triple_table'):raise ValueError(mode)
        self.base=base;self.mode=mode;self.chunk_size=chunk_size
        self.pair_table={};self.triple_table={} if mode=='triple_table' else None
        self.setup_addition_calls=0;self.setup_batches=0
        B=base.points;M=len(B)
        for i,P in enumerate(B):
            # Pair-row sums are transient, not an uncounted persistent array.
            pair_values=batch_add(base.curve,P,B[i:])
            self.setup_addition_calls+=M-i;self.setup_batches+=1
            for offset,S in enumerate(pair_values):
                j=i+offset
                self.pair_table.setdefault(S,(i,j))
                if self.triple_table is not None:
                    for start in range(j,M,chunk_size):
                        rights=B[start:start+chunk_size]
                        triples=batch_add(base.curve,S,rights)
                        self.setup_addition_calls+=len(rights);self.setup_batches+=1
                        for k,T in enumerate(triples,start):
                            self.triple_table.setdefault(T,(i,j,k))

    def query(self,target):
        stats={'addition_calls':0,'batches':0,'lookups':0}
        B=self.base.points
        if self.mode=='pair_table':
            for triples,residuals in triple_residual_batches(self.base,target,self.chunk_size,stats):
                for triple,residual in zip(triples,residuals):
                    stats['lookups']+=1
                    pair=self.pair_table.get(residual)
                    if pair is not None:
                        return tuple(B[i] for i in (*triple,*pair)),stats
            return None,stats
        candidates=iter(self.pair_table.items())
        while True:
            chunk=list(itertools.islice(candidates,self.chunk_size))
            if not chunk:return None,stats
            negatives=[self.base.curve.neg(S) for S,pair in chunk]
            residuals=batch_add(self.base.curve,target,negatives)
            stats['addition_calls']+=len(chunk);stats['batches']+=1
            for (S,pair),residual in zip(chunk,residuals):
                stats['lookups']+=1
                triple=self.triple_table.get(residual)
                if triple is not None:
                    return tuple(B[i] for i in (*pair,*triple)),stats

    def retained_graph_bytes(self):
        return object_graph_bytes((self.pair_table,self.triple_table))


def make_instance(fixture,target_count=64):
    start=perf_counter();base=FiveBase.auto(fixture);common_setup=perf_counter()-start
    seed=fixture['p']+271;rng=random.Random(seed)
    targets=[base.sample_point(rng) for _ in range(target_count)]
    corpus={'base':base.metadata(),'target_seed':seed,'targets':targets,
            'target_sampling':'uniform nonidentity points by coordinate rejection',
            'objective':'one witness R=P1+P2+P3+P4+P5; repeated summands and cancellation permitted',
            'common_base_setup_seconds':common_setup}
    return base,targets,corpus


def exhaustive_control(base):
    """Independent exact reachable set, then all group targets."""
    reachable={None}
    for _ in range(5):
        reachable={verify_add(S,P,base.p) for S in reachable for P in base.points}
    indexes=[FiveSumIndex(base,mode) for mode in ('pair_table','triple_table')]
    target=None;counts={index.mode:0 for index in indexes}
    for _ in range(base.n):
        for index in indexes:
            witness,_=index.query(target)
            assert (witness is not None)==(target in reachable)
            if witness is not None:
                assert len(witness)==5 and all(P in base.pointset for P in witness)
                assert verify_relation(witness,target,base.p)
                counts[index.mode]+=1
        target=verify_add(target,base.G,base.p)
    assert target is None
    return {'group_targets_checked_per_method':base.n,
            'five_sum_reachable_targets':len(reachable),
            'method_success_counts':counts,'failures':0}


def benchmark(fixture,target_count=64,repeats=3,chunk_size=64):
    base,targets,corpus=make_instance(fixture,target_count)
    methods={};expected=None
    for mode in ('pair_table','triple_table'):
        build_times=[];query_times=[];verify_times=[]
        for repeat in range(repeats):
            gc.collect()
            start=perf_counter();index=FiveSumIndex(base,mode,chunk_size)
            build_times.append(perf_counter()-start)
            start=perf_counter();answers=[index.query(R) for R in targets]
            query_times.append(perf_counter()-start)
            start=perf_counter()
            for R,(witness,stats) in zip(targets,answers):
                if witness is not None:
                    assert len(witness)==5 and all(P in base.pointset for P in witness)
                    assert verify_relation(witness,R,base.p)
            verify_times.append(perf_counter()-start)
            flags=[witness is not None for witness,stats in answers]
            if expected is None:expected=flags
            assert flags==expected
            if repeat==0:
                details={'pair_entries':len(index.pair_table),
                    'triple_entries':0 if index.triple_table is None else len(index.triple_table),
                    'retained_index_graph_bytes':index.retained_graph_bytes(),
                    'setup_addition_calls':index.setup_addition_calls,
                    'setup_batches':index.setup_batches,
                    'query_addition_calls':sum(s['addition_calls'] for _,s in answers),
                    'query_batches':sum(s['batches'] for _,s in answers),
                    'query_lookups':sum(s['lookups'] for _,s in answers),
                    'successes':sum(flags),'complete_negative_answers':target_count-sum(flags),
                    'timeouts':0}
            del index
        methods[mode]={**details,'setup_seconds_median':median(build_times),
            'query_seconds_median':median(query_times),'verify_seconds_median':median(verify_times),
            'setup_seconds_samples':build_times,'query_seconds_samples':query_times}
    control=exhaustive_control(base) if base.n<1100 else None
    corpus['reference_existence']=expected
    result={'fixture':fixture,'d':base.d,'fiber_count':len(base.constants),
        'fiber_parameters':base.fiber_parameters,'constants':base.constants,
        'M':len(base.points),'coordinate_roots':len(base.coordinate_roots),
        'target_count':target_count,'repeats':repeats,'chunk_size':chunk_size,
        'common_base_setup_seconds':corpus['common_base_setup_seconds'],
        'methods':methods,'all_group_targets_control':control,
        'memory_note':'Retained Python table object graph; not peak process RSS.',
        'shortcut_note':'No direct-three-sum shortcut. All repeated/cancelling summands retained.'}
    return result,corpus


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',default='10,14,18,20')
    parser.add_argument('--targets',type=int,default=64)
    parser.add_argument('--repeats',type=int,default=3)
    parser.add_argument('--chunk-size',type=int,default=64)
    parser.add_argument('--output-prefix',default='five_sum')
    args=parser.parse_args();fixtures=load_fixtures();results=[];corpora=[]
    for text_bits in args.bits.split(','):
        row,corpus=benchmark(fixtures[int(text_bits)],args.targets,args.repeats,args.chunk_size)
        results.append(row);corpora.append(corpus)
        print(json.dumps(row),flush=True)
    here=Path(__file__).parent
    (here/f'{args.output_prefix}_results.json').write_text(json.dumps(results,indent=2)+'\n')
    (here/f'{args.output_prefix}_corpus.json').write_text(json.dumps(corpora,indent=2)+'\n')


if __name__=='__main__':main()
