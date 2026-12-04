#!/usr/bin/env python3
"""Exact secp256k1 p+1 torus-factor-base parameter and sample checks.

This constructs coordinate membership filters, not a homomorphism from
secp256k1 to a torus, and does not recover an unknown discrete logarithm.
FLINT is used to prove primality of the complete supplied factorization.
The quadratic Dickson circuit is not a low-degree univariate composition.
"""
import argparse
import json
import math
from pathlib import Path
import random
import sys
from time import perf_counter

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'vendor'))
import flint
from flint import fmpz

P=2**256-2**32-977
N=int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141',16)
TORUS_ORDER=P+1
FACTORS={2:4,7322137:1,45422601869677:1,
         21759506893163426790183529804034058295931507131047955271:1}
M=16*45422601869677


def pair_mul(a,b,p=P):
    # Fp[i] with i^2=-1, irreducible since p=3 mod4.
    return ((a[0]*b[0]-a[1]*b[1])%p,
            (a[0]*b[1]+a[1]*b[0])%p)


def pair_pow(a,k,p=P):
    out=(1,0)
    while k:
        if k&1:out=pair_mul(out,a,p)
        a=pair_mul(a,a,p);k>>=1
    return out


def conjugate(a,p=P):return a[0],(-a[1])%p
def norm(a,p=P):return (a[0]*a[0]+a[1]*a[1])%p
def trace(a,p=P):return 2*a[0]%p


def torus_element(s,p=P):
    # (s+i)/(s-i) = ((s²-1)+2si)/(s²+1).
    inv=pow((s*s+1)%p,-1,p)
    return ((s*s-1)*inv%p,2*s*inv%p)


def dickson_pair(x,m,p=P):
    """Return D_m(x), D_(m+1)(x) with a 2-state binary quadratic circuit.

    D_0=2, D_1=x; a bit 0 maps (A,B)->(A²-2,AB-x),
    a bit 1 maps (A,B)->(AB-x,B²-2).
    """
    a,b=2,x%p
    for bit in bin(m)[2:]:
        product=(a*b-x)%p
        if bit=='0':a,b=(a*a-2)%p,product
        else:a,b=product,(b*b-2)%p
    return a,b


def ceil_nth_root(value,k):
    lo,hi=0,1<<((value.bit_length()+k-1)//k)
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**k>=value:hi=mid
        else:lo=mid
    return hi


def factor_analysis():
    product=1
    primality=[]
    for factor,exponent in FACTORS.items():
        proved=bool(fmpz(factor).is_prime())
        assert proved
        product*=factor**exponent
        primality.append({'prime':factor,'exponent':exponent,
                          'bits':factor.bit_length(),'flint_is_prime':proved})
    assert product==TORUS_ORDER
    small_part=16*7322137*45422601869677
    divisors=sorted({2**a*7322137**b*45422601869677**c
                    for a in range(5) for b in range(2) for c in range(2)})
    targets=[]
    for summands in (4,5):
        for constant,label in ((1,'n^(1/m)'),(math.factorial(summands),'(m!*n)^(1/m)')):
            value=constant*N
            target=ceil_nth_root(value,summands)
            below=max(d for d in divisors if d**summands<=value)
            above=min(d for d in divisors if d**summands>=value)
            targets.append({'summands':summands,'target_definition':label,
                'target_ceil':target,'target_log2':math.log2(value)/summands,
                'divisor_below':below,'divisor_below_log2':math.log2(below),
                'divisor_above':above,'divisor_above_log2':math.log2(above),
                'fibers_of_degree_M_to_reach_target':(target+M-1)//M})
    smooth=[]
    for bound_bits in (16,24,32,40,46,64,128):
        divisor=math.prod(f**e for f,e in FACTORS.items() if f<2**bound_bits)
        smooth.append({'prime_bound':2**bound_bits,'divisor':divisor,
                       'divisor_log2':math.log2(divisor)})
    return {'p':P,'p_plus_one':TORUS_ORDER,'complete_factorization':primality,
        'factor_product_matches':True,'small_part_excluding_184_bit_prime':small_part,
        'small_part_log2':math.log2(small_part),'smoothness_thresholds':smooth,
        'divisors_below_184_bit_factor':divisors,'targets':targets,
        'factor_hint_source':'https://www.preprints.org/manuscript/202611.2900',
        'factor_hint_scope':'Only the 45422601869677 divisor was taken as a search hint; all factors and product independently verified.'}


def kernel_generator():
    assert TORUS_ORDER%M==0
    for s in range(2,100):
        z=pair_pow(torus_element(s),TORUS_ORDER//M)
        if pair_pow(z,M)==(1,0) and all(pair_pow(z,M//q)!=(1,0) for q in (2,45422601869677)):
            assert norm(z)==1
            return s,z
    raise AssertionError('No kernel generator found')


def membership_samples(fiber_count=10,samples_per_fiber=64):
    seed_s,zeta=kernel_generator()
    fibers=[];used_c=set();rng=random.Random(2026120407)
    for s in range(2,100):
        t0=torus_element(s)
        z0=pair_pow(t0,M)
        c=trace(z0)
        if c in (2,P-2) or c in used_c:continue
        assert norm(t0)==1
        assert pair_pow(t0,P)==conjugate(t0)
        assert dickson_pair(trace(t0),M)[0]==c
        # c²-4 non-square: z0 is not in Fp and its roots lie in the norm-one torus.
        assert pow((c*c-4)%P,(P-1)//2,P)==P-1
        used_c.add(c)
        lifts=0;distinct_x=set();first_root=None;first_point=None;first_point_witness=None
        for _ in range(samples_per_fiber):
            exponent=rng.randrange(M)
            t=pair_mul(t0,pair_pow(zeta,exponent))
            assert norm(t)==1
            assert pair_pow(t,M)==z0
            assert pair_pow(t,P)==conjugate(t)
            assert pair_mul(t,conjugate(t))==(1,0)
            x=trace(t)
            assert dickson_pair(x,M)[0]==c
            distinct_x.add(x)
            if first_root is None:first_root={'kernel_exponent':exponent,'torus_element':t,'x':x}
            rhs=(x*x*x+7)%P
            y=pow(rhs,(P+1)//4,P)
            if y*y%P==rhs:
                assert y!=0
                lifts+=1
                assert (y*y-x*x*x-7)%P==0
                if first_point is None:
                    first_point=(x,y)
                    first_point_witness={'kernel_exponent':exponent,
                        'torus_element':t,'x':x,'y':y}
        assert len(distinct_x)==samples_per_fiber
        fibers.append({'parameter_s':s,'torus_coset_representative':t0,
            'image_t0_to_M':z0,'c':c,'c_hex':hex(c),
            'samples':samples_per_fiber,'distinct_sampled_x':len(distinct_x),
            'sampled_x_with_secp256k1_y_lifts':lifts,
            'example_root':first_root,'example_curve_point':first_point,
            'example_curve_point_witness':first_point_witness,
            'all_norm_frobenius_and_Dickson_checks_passed':True})
        if len(fibers)==fiber_count:break
    assert len(fibers)==fiber_count
    subsets=[]
    for k in sorted({min(4,fiber_count),fiber_count}):
        r=k*M
        lifts=sum(f['sampled_x_with_secp256k1_y_lifts'] for f in fibers[:k])
        subsets.append({'fibers':k,'coordinate_roots_exact':r,
            'coordinate_roots_log2':math.log2(r),
            'curve_points_lower_bound_from_verified_samples':2*lifts,
            'curve_points_rigorous_upper_bound':2*r,
            'curve_points_heuristic_if_y_lifts_balance':r,
            'sampled_roots':k*samples_per_fiber,'sampled_roots_with_y_lifts':lifts,
            'five_sum_expected_unordered_relation_count_heuristic':r**5/(120*N),
            'four_sum_expected_unordered_relation_count_heuristic':r**4/(24*N)})
    return {'M':M,'M_bits':M.bit_length(),'M_log2':math.log2(M),
        'kernel_generator_parameter_s':seed_s,'kernel_generator':zeta,
        'kernel_exact_order_M_verified':True,'kernel_order_prime_factors':[2,45422601869677],
        'fiber_count':fiber_count,'fibers':fibers,
        'union_distinct_coordinate_roots_exact':fiber_count*M,
        'union_coordinate_roots_log2':math.log2(fiber_count*M),
        'samples_total':fiber_count*samples_per_fiber,
        'sampled_x_with_curve_lifts_total':sum(f['sampled_x_with_secp256k1_y_lifts'] for f in fibers),
        'curve_factor_base_size_status':'Unknown exactly. kM is the coordinate-root count, not the number of E(Fp) points. Roughly kM points is a heuristic after averaging 0/2 y-lifts; rigorous upper bound is 2kM.',
        'subset_summaries':subsets,
        'binary_Dickson_quadratic_state_updates':2*M.bit_length(),
        'union_fibers_product_tree_additional_quadratic_constraints':fiber_count-1,
        'curve_membership_additional_quadratic_constraints':2,
        'five_sum_expected_unordered_relation_count_heuristic':(fiber_count*M)**5/(120*N),
        'four_sum_expected_unordered_relation_count_heuristic':(fiber_count*M)**4/(24*N)}


def toy_split_checks():
    """Exhaustive split-fiber tests, including non-split counterexamples."""
    output=[]
    for p,m in ((211,4),(211,53),(823,8),(823,103)):
        assert (p+1)%m==0
        c=None
        for s in range(2,p):
            candidate=dickson_pair(trace(torus_element(s,p),p),m,p)[0]
            if candidate not in (2,p-2):c=candidate;break
        assert c is not None
        roots=[x for x in range(p) if dickson_pair(x,m,p)[0]==c]
        assert len(roots)==m
        assert all(pow((x*x-4)%p,(p-1)//2,p)==p-1 for x in roots)
        empty_trace_value=None
        for candidate in range(p):
            if candidate in (2,p-2):continue
            if pow((candidate*candidate-4)%p,(p-1)//2,p)!=p-1:continue
            if not any(dickson_pair(x,m,p)[0]==candidate for x in range(p)):
                empty_trace_value=candidate;break
        output.append({'p':p,'m':m,'constructed_c':c,'Fp_roots_exact':len(roots),
                       'norm_one_trace_c_with_zero_Fp_roots':empty_trace_value})
    return output


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fibers',type=int,default=10)
    parser.add_argument('--samples-per-fiber',type=int,default=64)
    args=parser.parse_args()
    assert 1<=args.fibers<=30 and 1<=args.samples_per_fiber<=10000
    start=perf_counter()
    assert P%4==3 and bool(fmpz(P).is_prime())
    result={'status':'exact torus membership construction; no private scalar recovered',
            'flint_version':flint.__version__,
            'factorization':factor_analysis(),
            'full_size_samples':membership_samples(args.fibers,args.samples_per_fiber),
            'toy_all_roots_split_checks':toy_split_checks()}
    result['elapsed_seconds']=perf_counter()-start
    (HERE/'torus_parameter_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
