#!/usr/bin/env python3
"""Executed relation-finding research; no practical secp256k1 break.

Compare identical H-closed factor bases using full, negation, and sixfold
pair-sum indexes. Complete toy discrete-log recovery uses public relations
and modular elimination, never a scalar oracle. Reference BSGS is included.
"""
import argparse
import gc
import json
import math
from pathlib import Path
import random
import secrets
import statistics
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from secp256k1_mapping_lab import Curve
from sympy import sqrt_mod


def batch_add(curve, left, rights):
    """Montgomery batch inversion; same arithmetic for every index variant."""
    if left is None:
        return list(rights)
    p=curve.p
    x,y=left
    out=[None]*len(rights)
    work=[]
    product=1
    for i,point in enumerate(rights):
        if point is None:
            out[i]=left
            continue
        xx,yy=point
        if xx==x:
            if (yy+y)%p==0:
                continue
            denominator=2*y%p
            numerator=3*x*x%p
        else:
            denominator=(xx-x)%p
            numerator=(yy-y)%p
        work.append((i,xx,numerator,denominator,product))
        product=product*denominator%p
    inverse=pow(product,-1,p)
    for i,xx,numerator,denominator,prefix in reversed(work):
        inv_den=inverse*prefix%p
        inverse=inverse*denominator%p
        slope=numerator*inv_den%p
        xxx=(slope*slope-x-xx)%p
        out[i]=(xxx,(slope*(x-xxx)-y)%p)
    return out


def verify_add(left,right,p):
    """Independent chord/tangent implementation for returned witnesses."""
    if left is None: return right
    if right is None: return left
    a,b=left
    c,d=right
    if a==c and (b+d)%p==0: return None
    num,den=(3*a*a,2*b) if left==right else (d-b,c-a)
    # Fermat inversion is deliberately independent of the experiment's
    # extended-Euclidean and batched inversions.
    slope=(num%p)*pow(den%p,p-2,p)%p
    x=(slope*slope-a-c)%p
    y=(slope*(a-x)-b)%p
    return x,y


def verify_relation(points,target,p):
    out=None
    for point in points:
        assert point is None or (point[1]*point[1]-point[0]**3-7)%p==0
        out=verify_add(out,point,p)
    return out==target


class OrbitBase:
    def __init__(self,fixture,orbit_count,seed):
        self.fixture=fixture
        self.p=fixture['p']; self.n=fixture['n']
        assert self.p%12==7
        self.curve=Curve(self.p)
        self.G=tuple(fixture['G'])
        for seed_beta in range(2,100):
            beta=pow(seed_beta,(self.p-1)//3,self.p)
            if beta!=1: break
        assert beta**3%self.p==1 and beta!=1
        self.beta=beta
        self.beta_powers=(1,beta,beta*beta%self.p)
        root=int(sqrt_mod(-3,self.n))
        lam=((-1+root)*pow(2,-1,self.n))%self.n
        if self.curve.mul(lam,self.G)!=self.transform(self.G,1):
            lam=(-1-lam)%self.n
        assert self.curve.mul(lam,self.G)==self.transform(self.G,1)
        self.lam=lam
        positive=(1,lam,lam*lam%self.n)
        self.multipliers=positive+tuple(-a%self.n for a in positive)
        rng=random.Random(seed)
        excluded={self.transform(self.G,h) for h in range(6)}
        used=set(); self.reps=[]; self.orbits=[]; self.points=[]; self.labels={}
        while len(self.reps)<orbit_count:
            x=rng.randrange(self.p)
            rhs=(x*x*x+7)%self.p
            y=pow(rhs,(self.p+1)//4,self.p)
            if y*y%self.p!=rhs: continue
            point=(x,y)
            orbit=tuple(self.transform(point,h) for h in range(6))
            if point in used or point in excluded: continue
            rep=min(orbit)
            orbit=tuple(self.transform(rep,h) for h in range(6))
            assert len(set(orbit))==6
            j=len(self.reps)
            self.reps.append(rep); self.orbits.append(orbit)
            for h,pp in enumerate(orbit):
                used.add(pp); self.points.append(pp)
                self.labels[pp]=(j,self.multipliers[h])
        self.pointset=set(self.points)
        self.negative_points=[self.curve.neg(pp) for pp in self.points]
        assert not self.pointset.intersection(excluded)

    def transform(self,point,h):
        if point is None: return None
        x,y=point
        return x*self.beta_powers[h%3]%self.p, y if h<3 else -y%self.p

    def sample_point(self,rng):
        while True:
            x=rng.randrange(self.p)
            rhs=(x*x*x+7)%self.p
            y=pow(rhs,(self.p+1)//4,self.p)
            if y*y%self.p==rhs:
                return (x,y if rng.randrange(2) else -y%self.p)


class PairIndex:
    def __init__(self,base,mode):
        self.base=base; self.mode=mode; self.table={}; self.additions=0
        if mode=='full':
            reps=base.points; hs=[0]
        elif mode=='negation':
            reps=[p for p in base.points if p[1]<base.p-p[1]]; hs=[0,3]
        elif mode=='sixfold':
            reps=base.reps; hs=list(range(6))
        else: raise ValueError(mode)
        transformed=[[base.transform(rep,h) for h in hs] for rep in reps]
        self.allowed_h=hs
        # Every method uses the same fixed batch inversion implementation.
        for i,left in enumerate(reps):
            rights=[q for orbit in transformed[i:] for q in orbit]
            self.additions+=len(rights)
            for start in range(0,len(rights),256):
                chunk=rights[start:start+256]
                sums=batch_add(base.curve,left,chunk)
                for right,s in zip(chunk,sums):
                    key=self.key(s)
                    if key not in self.table:
                        self.table[key]=(s,left,right)

    def key(self,point):
        if point is None: return None
        if self.mode=='full': return point
        if self.mode=='negation': return point[0]
        x=point[0]
        return x*x*x%self.base.p

    def query(self,target):
        curve=self.base.curve
        for index,(point,negative) in enumerate(zip(self.base.points,self.base.negative_points)):
            needed=curve.add(target,negative)
            witness=self.table.get(self.key(needed))
            if witness is None: continue
            oldsum,left,right=witness
            for h in self.allowed_h:
                if self.base.transform(oldsum,h)==needed:
                    return (point,self.base.transform(left,h),self.base.transform(right,h)),index+1
            raise AssertionError('key collision did not lift to an allowed automorphism')
        return None,len(self.base.points)

    def query_in_order(self,target,order):
        """Same complete search, with a publicly chosen point visitation order."""
        for work,i in enumerate(order,1):
            needed=self.base.curve.add(target,self.base.negative_points[i])
            witness=self.table.get(self.key(needed))
            if witness is None: continue
            oldsum,left,right=witness
            for h in self.allowed_h:
                if self.base.transform(oldsum,h)==needed:
                    return (self.base.points[i],self.base.transform(left,h),self.base.transform(right,h)),work
            raise AssertionError('key collision did not lift')
        return None,len(self.base.points)


def object_graph_bytes(value):
    """Retained Python object graph size, NOT process peak RSS."""
    seen=set(); stack=[value]; total=0
    while stack:
        obj=stack.pop(); identity=id(obj)
        if identity in seen: continue
        seen.add(identity); total+=sys.getsizeof(obj)
        if isinstance(obj,dict):
            stack.extend(obj.keys()); stack.extend(obj.values())
        elif isinstance(obj,(tuple,list)):
            stack.extend(obj)
    return total


def full_solution_exists(curve,points,target):
    pairset={curve.add(a,b) for i,a in enumerate(points) for b in points[i:]}
    return any(curve.add(target,curve.neg(p)) in pairset for p in points)


def benchmark(fixture,repeats,target_count):
    start=perf_counter()
    orbit_count=max(2,round((6*fixture['n'])**(1/3)/6))
    base=OrbitBase(fixture,orbit_count,fixture['p']+173)
    common_setup=perf_counter()-start
    rng=random.Random(fixture['p']+271)
    targets=[base.sample_point(rng) for _ in range(target_count)]
    outputs={}
    existence=None
    for mode in ('full','negation','sixfold'):
        builds=[]; queries=[]; verification=[]
        for repeat in range(repeats):
            gc.collect()
            start=perf_counter(); index=PairIndex(base,mode); builds.append(perf_counter()-start)
            start=perf_counter(); answers=[index.query(q) for q in targets]; queries.append(perf_counter()-start)
            start=perf_counter()
            for q,(points,work) in zip(targets,answers):
                if points is not None:
                    assert all(p in base.pointset for p in points)
                    assert verify_relation(points,q,base.p)
            verification.append(perf_counter()-start)
            flags=[witness is not None for witness,work in answers]
            if existence is None: existence=flags
            assert flags==existence
            if repeat==0:
                details={
                    'setup_addition_calls':index.additions,
                    'stored_entries':len(index.table),
                    'retained_table_graph_bytes':object_graph_bytes(index.table),
                    'query_addition_calls':sum(work for _,work in answers),
                    'successes':sum(flags),
                }
            del index
        outputs[mode]={**details,'setup_seconds_median':statistics.median(builds),
                       'query_seconds_median':statistics.median(queries),
                       'verification_seconds_median':statistics.median(verification),
                       'setup_seconds_samples':builds,'query_seconds_samples':queries}
    # Complete existence comparison with direct arithmetic on the smallest case.
    exhaustive=None
    if fixture['n']<1100:
        indexes=[PairIndex(base,mode) for mode in ('full','negation','sixfold')]
        target=None
        for _ in range(fixture['n']):
            truth=full_solution_exists(base.curve,base.points,target)
            for index in indexes:
                witness,_=index.query(target)
                assert (witness is not None)==truth
                if witness: assert verify_relation(witness,target,base.p)
            target=base.curve.add(target,base.G)
        assert target is None
        exhaustive=fixture['n']
    return {'fixture':fixture,'factor_base_points':len(base.points),'orbit_count':orbit_count,
            'common_base_setup_seconds':common_setup,'target_count':target_count,'repeats':repeats,
            'all_group_targets_existence_checked':exhaustive,'methods':outputs}


class Echelon:
    def __init__(self,size,modulus):
        self.size=size; self.modulus=modulus; self.rows={}

    def insert(self,row):
        p=self.modulus
        row=[a%p for a in row]
        for pivot,old in sorted(self.rows.items()):
            coefficient=row[pivot]
            if coefficient:
                for j in range(pivot,len(row)):
                    row[j]=(row[j]-coefficient*old[j])%p
        pivot=next((i for i in range(self.size) if row[i]),None)
        if pivot is None:
            assert row[-1]==0,'inconsistent verified relation'
            return False
        inv=pow(row[pivot],-1,p)
        self.rows[pivot]=[a*inv%p for a in row]
        return True

    def solution(self):
        if len(self.rows)!=self.size: return None
        out=[0]*self.size
        for pivot,row in sorted(self.rows.items(),reverse=True):
            out[pivot]=(row[-1]-sum(row[j]*out[j] for j in range(pivot+1,self.size)))%self.modulus
        return out


def recover_by_relations(base,public_q,mode,seed=919,query_strategy='fixed'):
    """Inputs contain no target scalar, scalar table, or factor-base logs."""
    start=perf_counter(); index=PairIndex(base,mode); setup=perf_counter()-start
    matrix=Echelon(len(base.reps)+1,base.n)
    rng=random.Random(seed)
    attempts=valid=dependent=zero_target=0
    target_time=query_time=verify_time=linear_time=0.0
    query_additions=0
    start_total=perf_counter()
    while len(matrix.rows)<matrix.size and attempts<200*matrix.size:
        attempts+=1
        a=rng.randrange(base.n); b=rng.randrange(1,base.n)
        start=perf_counter()
        target=base.curve.add(base.curve.mul(a,base.G),base.curve.mul(b,public_q))
        target_time+=perf_counter()-start
        if target is None:
            zero_target+=1
            continue # Do not attribute accidental direct collisions to this method.
        start=perf_counter()
        if query_strategy=='fixed':
            witnesses,work=index.query(target)
        elif query_strategy=='rotate':
            count=len(base.points)
            offset=(attempts*17)%count
            order=list(range(offset,count))+list(range(offset))
            witnesses,work=index.query_in_order(target,order)
        elif query_strategy=='missing_pivot':
            missing=[j for j in range(len(base.reps)) if j not in matrix.rows]
            present=[j for j in range(len(base.reps)) if j in matrix.rows]
            offset=attempts%6
            order=[6*j+(h+offset)%6 for j in missing+present for h in range(6)]
            witnesses,work=index.query_in_order(target,order)
        else: raise ValueError(query_strategy)
        query_additions+=work
        query_time+=perf_counter()-start
        if witnesses is None: continue
        start=perf_counter(); assert verify_relation(witnesses,target,base.p); verify_time+=perf_counter()-start
        valid+=1
        row=[0]*(matrix.size+1)
        for point in witnesses:
            j,coefficient=base.labels[point]
            row[j]=(row[j]+coefficient)%base.n
        row[-2]=-b%base.n; row[-1]=a
        start=perf_counter(); independent=matrix.insert(row); linear_time+=perf_counter()-start
        dependent+=not independent
    start=perf_counter(); solution=matrix.solution(); linear_time+=perf_counter()-start
    online=perf_counter()-start_total
    recovered=None if solution is None else solution[-1]
    if recovered is not None:
        assert base.curve.mul(recovered,base.G)==public_q
    return {'mode':mode,'query_strategy':query_strategy,'recovered_scalar':recovered,'rank':len(matrix.rows),'unknowns':matrix.size,
            'attempts':attempts,'verified_relations':valid,'dependent_relations':dependent,
            'zero_targets_skipped':zero_target,'setup_seconds':setup,'online_seconds':online,
            'target_construction_seconds':target_time,'relation_query_seconds':query_time,
            'verification_seconds':verify_time,'linear_algebra_seconds':linear_time,
            'total_seconds':setup+online,'stored_pair_entries':len(index.table),
            'query_addition_calls':query_additions}


def bsgs(curve,G,n,Q):
    m=math.isqrt(n)+1
    table={}; point=None
    for j in range(m):
        if point not in table: table[point]=j
        point=curve.add(point,G)
    stride=curve.neg(curve.mul(m,G)); point=Q
    for i in range(m+1):
        j=table.get(point)
        if j is not None:
            candidate=(i*m+j)%n
            if curve.mul(candidate,G)==Q: return candidate,len(table)
        point=curve.add(point,stride)
    raise AssertionError('BSGS failed')


def extraction(fixture,modes):
    start=perf_counter()
    orbit_count=max(2,round((6*fixture['n'])**(1/3)/6))
    base=OrbitBase(fixture,orbit_count,fixture['p']+173)
    common_setup=perf_counter()-start
    # Secret used only by the challenge harness, never passed to a solver.
    secret=secrets.randbelow(base.n-1)+1
    public_q=base.curve.mul(secret,base.G)
    rows=[]
    for mode in modes:
        row=recover_by_relations(base,public_q,mode)
        row['total_seconds_including_base']=common_setup+row['total_seconds']
        row['ground_truth_matches']=row['recovered_scalar']==secret
        assert row['ground_truth_matches']
        rows.append(row)
    start=perf_counter(); generic,entries=bsgs(base.curve,base.G,base.n,public_q); elapsed=perf_counter()-start
    assert generic==secret
    return {'fixture':fixture,'public_q':public_q,'factor_base_points':len(base.points),
            'common_base_setup_seconds':common_setup,'methods':rows,
            'bsgs':{'recovered_scalar':generic,'total_seconds':elapsed,'table_entries':entries,
                    'ground_truth_matches':True},
            'ground_truth_disclosed_after_solver_runs':secret}


def fixtures():
    paths=[ROOT/'new_research/baseline_design/curve_fixtures.json',
           ROOT/'new_research/baseline_design/large_curve_fixtures.json']
    all_fixtures=[]
    for path in paths:
        if path.exists(): all_fixtures.extend(json.loads(path.read_text()))
    return all_fixtures


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits',type=int,nargs='+',default=[10,14,18,20,24,28])
    ap.add_argument('--curves-per-size',type=int,default=1)
    ap.add_argument('--curve-offset',type=int,default=0)
    ap.add_argument('--repeats',type=int,default=3)
    ap.add_argument('--targets',type=int,default=96)
    ap.add_argument('--extract',action='store_true')
    ap.add_argument('--output',default='new_research/orbit_relation_results.json')
    args=ap.parse_args()
    chosen=[]
    for bits in args.bits:
        chosen.extend([f for f in fixtures() if f['field_bits']==bits][args.curve_offset:args.curve_offset+args.curves_per_size])
    if len(chosen)<len(args.bits): raise ValueError('missing requested curve fixtures')
    output={'description':'same instances and batch inversion; no full-size secp256k1 recovery',
            'memory_metric':'retained Python object graph bytes; not process peak RSS',
            'benchmarks':[],'extractions':[]}
    destination=ROOT/args.output
    for fixture in chosen:
        result=benchmark(fixture,args.repeats,args.targets)
        output['benchmarks'].append(result)
        destination.write_text(json.dumps(output,indent=2)+'\n')
        print(json.dumps({'event':'benchmark_complete','p':fixture['p'],'n':fixture['n'],
                          'M':result['factor_base_points'],
                          'setup_seconds':{k:v['setup_seconds_median'] for k,v in result['methods'].items()},
                          'online_seconds':{k:v['query_seconds_median'] for k,v in result['methods'].items()},
                          'entries':{k:v['stored_entries'] for k,v in result['methods'].items()}}),flush=True)
        if args.extract:
            result=extraction(fixture,('full','negation','sixfold'))
            output['extractions'].append(result)
            destination.write_text(json.dumps(output,indent=2)+'\n')
            print(json.dumps({'event':'extraction_complete','p':fixture['p'],'n':fixture['n'],
                              'totals':{row['mode']:row['total_seconds'] for row in result['methods']},
                              'generic_seconds':result['bsgs']['total_seconds'],
                              'all_verified':all(row['ground_truth_matches'] for row in result['methods'])}),flush=True)
    print('Saved '+str(destination),flush=True)


if __name__=='__main__': main()
