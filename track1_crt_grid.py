#!/usr/bin/env python3
"""Toy verification of balanced rational sums and multimodular grid evaluation.

For m=1 every small-prime grid is built in full. For m=2 grids above the
reported cell cap are evaluated only at requested targets, with the same
axis-by-axis contraction. No resource extrapolation uses pruned timings.
"""
import json
from itertools import product
from math import prod

from track1_blocks import (
    baby_factors, canonical_padic_deuring_lift, flint, multiples,
    proj_mul_mod_M,
)
import numpy as np
from sympy import nextprime


def rational_tree(left, right, stride):
    """Four numerators encoded by X=T, Z=T^stride; root X-degree < stride."""
    layer = []
    for (dx, lx), (dz, rz) in zip(left, right):
        dz_encoded = dz.inflate(stride)
        nums = [a*b.inflate(stride) for a, b in product(lx, rz)]
        layer.append((dx, dz_encoded, nums))
    while len(layer) > 1:
        merged = []
        for i in range(0, len(layer)-1, 2):
            dx, dz, ns = layer[i]
            ex, ez, ms = layer[i+1]
            nums = [a*(ex*ez) + b*(dx*dz) for a, b in zip(ns, ms)]
            merged.append((dx*ex, dz*ez, nums))
        if len(layer) % 2:
            merged.append(layer[-1])
        layer = merged
    dx, dz, nums = layer[0]
    return dx, dz.deflate(stride), nums


def multidigits(e, radix, m):
    digits = []
    for _ in range(m):
        e, r = divmod(e, radix)
        digits.append(r)
    assert e == 0
    return tuple(digits)


def prime_grid_values(tensor, targets, q, cap):
    d = tensor.shape[0]
    arity = len(tensor.shape)
    powers = np.array([[pow(z, i, q) for i in range(d)] for z in range(q)],
                      dtype=np.int64)
    # The tests use small q,d. Every contraction reduces before the next one.
    assert d*(q-1)**2 < 2**63
    values = tensor % q
    if max(q,d)**arity <= cap:
        for axis in range(arity):
            values = np.moveaxis(np.tensordot(powers, values, axes=(1, axis)),
                                 0, axis) % q
        return [int(values[tuple(z%q for z in node)]) for node in targets], True
    result = []
    for node in targets:
        v = values
        for z in node:
            v = np.tensordot(powers[z%q], v, axes=(0, 0)) % q
        result.append(int(v))
    return result, False


def crt_evaluate(poly, stride, nodes, modulus, m, cap):
    # Both partial degrees are < stride, even for the padded zero coefficients.
    radix = 1
    while radix**m < stride:
        radix += 1
    tensor = np.zeros((radix,)*(2*m),dtype=np.int64)
    terms = []
    for pos, coeff in enumerate(poly.coeffs()):
        if not coeff:
            continue
        j,i = divmod(pos,stride)
        address = multidigits(i,radix,m) + multidigits(j,radix,m)
        terms.append((address,int(coeff)))
        tensor[address] = int(coeff)
    nodes_expanded = [tuple(pow(coord,radix**j,modulus)
                           for coord in node for j in range(m)) for node in nodes]
    bound = max(1,len(terms)) * modulus**(1+2*m*(radix-1))
    residues = [0]*len(nodes)
    combined, q, full, pruned = 1, 1, [], []
    while combined <= bound:
        q = int(nextprime(q))
        values, is_full = prime_grid_values(tensor,nodes_expanded,q,cap)
        inv = pow(combined,-1,q)
        residues = [r + combined*(((v-r)*inv) % q) for r,v in zip(residues,values)]
        combined *= q
        (full if is_full else pruned).append(q)
    # Independently check the exact pre-reduction integer for every target.
    for r, node in zip(residues,nodes_expanded):
        exact = sum(c*prod(z**e for z,e in zip(node,exps))
                    for exps,c in terms)
        assert r == exact and r < combined
    stats = dict(radix=radix, digits=m, targets=len(nodes),
                 full_q=full, pruned_q=pruned, crt_bits=combined.bit_length())
    return [r % modulus for r in residues], stats


def check(p,n,base,k,m,width,cap):
    M = p**3
    ctx = flint.fmpz_mod_poly_ctx(M)
    G = (*canonical_padic_deuring_lift(*base,p,n,3),1)
    R = proj_mul_mod_M(k,G,M)
    count = (n-1)//2
    giants = (count+1)//width-1
    left,right = baby_factors(ctx,list(multiples(G,width-1,M)),
                               list(multiples(R,width-1,M)))
    stride = 2*width+2
    dx,dz,nums = rational_tree(left,right,stride)
    giant_g = list(multiples(proj_mul_mod_M(width,G,M),giants,M))
    giant_r = list(multiples(proj_mul_mod_M(width,R,M),giants,M))
    nodes = [(a[0],b[0]) for a,b in zip(giant_g,giant_r)]
    totals = [0]*len(nodes)
    records = []
    for (eta,eps), num in zip(product(range(2),repeat=2),nums):
        vals,stats = crt_evaluate(num,stride,nodes,M,m,cap)
        records.append(stats)
        for j,v in enumerate(vals):
            totals[j] += v*giant_g[j][1]**eta * giant_r[j][1]**eps
    subtotal = sum(v*pow(int(dx(x)*dz(z)),-1,M) for v,(x,z) in zip(totals,nodes))
    # Direct reference also verifies each individual block and every boundary.
    direct = [b[0]*pow(a[0],-1,M)%M for a,b in
              zip(multiples(G,count,M),multiples(R,count,M))]
    for j,((x,z),total) in enumerate(zip(nodes,totals), start=1):
        block = sum(direct[j*width-1:(j+1)*width-1])
        assert (total - int(dx(x)*dz(z))*block) % M == 0
    trace = (sum(direct[:width-1])+subtotal+sum(direct[(giants+1)*width-1:])) % M
    assert trace == sum(direct) % M
    assert k != 1 or trace == count
    return dict(p=p,n=n,k=k,digits=m,trace_mod_p3=trace,grid_cell_cap=cap,
                blocks_verified=giants,full_grid_prime_counts=[len(r['full_q']) for r in records],
                pruned_prime_counts=[len(r['pruned_q']) for r in records],
                radices=[r['radix'] for r in records],
                max_crt_bits=max(r['crt_bits'] for r in records))


if __name__ == "__main__":
    cases = [(43,31,(2,12),2), (211,199,(3,33),4)]
    results = [check(p,n,G,k,m,width,262144 if m == 1 else 65536) for p,n,G,width in cases
               for k in (1,3) for m in (1,2)]
    print(json.dumps(results,indent=2))
