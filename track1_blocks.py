#!/usr/bin/env python3
"""Exact BSGS/multipoint evaluation of x cross-traces on fixed synthetic toy E7 curves.

The complexity statement in the accompanying report is an arithmetic upper
bound for the blocked algorithm with fast univariate polynomial operations. The
reference walk in the test harness is independent of the blocked evaluator.
"""
from __future__ import annotations

import json
from math import isqrt, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / ".pylibs"))

import flint
from blueprint_obj1_cm_comparison_microscope import (
    canonical_padic_deuring_lift, complete_add_mod_M, proj_mul_mod_M,
)


def matadd(A, B, sign=1):
    return [[x + sign*y for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


def square_product(A, B):
    """Strassen over any of the coefficient rings used here."""
    size = len(A)
    if size <= 2:
        return [[sum(A[i][k]*B[k][j] for k in range(size))
                 for j in range(size)] for i in range(size)]
    mid = size // 2

    def quarters(M):
        return [ [row[c:c+mid] for row in M[r:r+mid]]
                 for r in (0, mid) for c in (0, mid)]

    a, b, c, d = quarters(A)
    e, f, g, h = quarters(B)
    m1 = square_product(matadd(a, d), matadd(e, h))
    m2 = square_product(matadd(c, d), e)
    m3 = square_product(a, matadd(f, h, -1))
    m4 = square_product(d, matadd(g, e, -1))
    m5 = square_product(matadd(a, b), h)
    m6 = square_product(matadd(c, a, -1), matadd(e, f))
    m7 = square_product(matadd(b, d, -1), matadd(g, h))
    top_left = matadd(matadd(matadd(m1, m4), m5, -1), m7)
    bot_right = matadd(matadd(matadd(m1, m2, -1), m3), m6)
    return ([x+y for x, y in zip(top_left, matadd(m3, m5))]
            + [x+y for x, y in zip(matadd(m2, m4), bot_right)])


def rect_product(A, B):
    """Tile by the smallest dimension, padding edge tiles with zeros."""
    rows, inner, cols = len(A), len(B), len(B[0])
    size = 1 << (min(rows, inner, cols)-1).bit_length()
    output = [[0 for _ in range(cols)] for _ in range(rows)]

    def tile(M, r, c):
        return [[M[i][j] if i < len(M) and j < len(M[0]) else 0
                 for j in range(c, c+size)] for i in range(r, r+size)]

    for r in range(0, rows, size):
        for c in range(0, cols, size):
            for k in range(0, inner, size):
                tile_product = square_product(tile(A, r, k), tile(B, k, c))
                for i in range(min(size, rows-r)):
                    for j in range(min(size, cols-c)):
                        output[r+i][c+j] += tile_product[i][j]
    return output


def product_layers(polys):
    layers = [polys]
    while len(polys) > 1:
        polys = [prod(polys[i:i+2]) for i in range(0, len(polys), 2)]
        layers.append(polys)
    return layers


def interpolate(ctx, nodes, values):
    """CRT interpolation over Z/p^3 for nodes with unit differences."""
    tree = product_layers([ctx.gen()-z for z in nodes])
    h = tree[-1][0]
    denoms = h.derivative().multipoint_evaluate(nodes)
    level = [ctx([v/d]) for v, d in zip(values, denoms)]
    for factors in tree[:-1]:
        level = [level[i]*factors[i+1] + level[i+1]*factors[i]
                 if i+1 < len(level) else level[i] for i in range(0, len(level), 2)]
    return h, level[0]


def compose_bivariate(coeffs, substitution, h):
    """Compute sum_j coeffs[j](X) substitution(X)^j modulo monic h."""
    ctx = h.context()
    power_count = isqrt(len(coeffs)) or 1
    width = max(poly.degree() for poly in coeffs) + 1
    if width == 0:
        return ctx.zero()
    powers = [ctx.one()]
    for _ in range(power_count):
        powers.append((powers[-1]*substitution) % h)

    # Matrix columns are chunks of the power's X-coefficients. Products
    # inside the matrix are ordinary polynomial products of length O(width).
    chunks = [[ctx([poly[i] for i in range(pos, min(pos+width, h.degree()))])
               for pos in range(0, h.degree(), width)] for poly in powers[:-1]]
    groups = [coeffs[i:i+power_count] for i in range(0, len(coeffs), power_count)]
    groups[-1] += [ctx.zero()] * (power_count-len(groups[-1]))
    products = rect_product(groups, chunks)
    result = ctx.zero()
    for row in reversed(products):
        expanded = [0] * ((len(row)+1)*width)
        for block, polynomial in enumerate(row):
            for offset, val in enumerate(polynomial.coeffs()):
                expanded[block*width+offset] += val
        result = (result*powers[-1] + ctx(expanded)) % h
    return result


def affine(P, modulus):
    inv_z = pow(P[2], -1, modulus)
    return (P[0]*inv_z % modulus, P[1]*inv_z % modulus)


def multiples(P, count, modulus):
    Q = (0, 1, 0)
    for _ in range(count):
        Q = complete_add_mod_M(Q, P, modulus)
        yield affine(Q, modulus)


def baby_factors(ctx, baby_g, baby_r):
    """Separated coordinate factors, including baby zero as x(V)/x(U)."""
    X = ctx.gen()
    left = [(X, (ctx.one(), ctx.zero()))]
    right = [(ctx.one(), (X, ctx.zero()))]
    for (u, v), (w, z) in zip(baby_g, baby_r):
        # 1/x(U+A) = (u X^2 + u^2 X + 14 + 2v Y)/(u^2 X^2-28X-28u)
        left.append((u*u*X**2 - 28*X - 28*u,
                     (u*X**2 + u*u*X + 14, ctx(2*v))))
        # x(V+B) = (w X^2 + w^2 X + 14 - 2z Y)/(X-w)^2
        right.append(((X-w)**2, (w*X**2 + w*w*X + 14, ctx(-2*z))))
    return left, right


def clear_denominators(factors):
    den = product_layers([d for d, _ in factors])[-1][0]
    terms = []
    for d, nums in factors:
        cofactor = den // d
        terms.append([cofactor * num for num in nums])
    return den, terms


def blocked_trace(G, R, n, p):
    modulus = p**3
    ctx = flint.fmpz_mod_poly_ctx(modulus)
    count = (n-1)//2
    width = 1
    while (width+1)**3 <= count:
        width += 1
    # Full rectangles are m = j*width+i, j=1..giants and i=0..width-1.
    giants = (count+1)//width-1
    baby_g = list(multiples(G, width-1, modulus))
    baby_r = list(multiples(R, width-1, modulus))
    partial = sum(B[0]*pow(A[0], -1, modulus) for A, B in zip(baby_g, baby_r))
    first_tail = (giants+1)*width
    for m in range(first_tail, count+1):
        gx = affine(proj_mul_mod_M(m, G, modulus), modulus)[0]
        rx = affine(proj_mul_mod_M(m, R, modulus), modulus)[0]
        partial += rx*pow(gx, -1, modulus)
    gstep = proj_mul_mod_M(width, G, modulus)
    rstep = proj_mul_mod_M(width, R, modulus)
    gx, gy = map(list, zip(*multiples(gstep, giants, modulus)))
    rx, ry = map(list, zip(*multiples(rstep, giants, modulus)))
    h, subst = interpolate(ctx, gx, rx)
    left, right = baby_factors(ctx, baby_g, baby_r)
    den_g, terms_g = clear_denominators(left)
    den_r, terms_r = clear_denominators(right)
    den_g_values = den_g.multipoint_evaluate(gx)
    den_r_values = den_r.multipoint_evaluate(rx)
    full = [0]*giants
    for eta in range(2):
        for eps in range(2):
            lpolys = [pair[eta] for pair in terms_g]
            rpolys = [pair[eps] for pair in terms_r]
            lsize = max(poly.degree() for poly in lpolys)+1
            rsize = max(poly.degree() for poly in rpolys)+1
            if min(lsize, rsize) == 0:
                continue
            A = [[poly[j] for poly in rpolys] for j in range(rsize)]
            B = [[poly[i] for i in range(lsize)] for poly in lpolys]
            coeffs = [ctx(row) for row in rect_product(A, B)]
            polynomial = compose_bivariate(coeffs, subst, h)
            for j, val in enumerate(polynomial.multipoint_evaluate(gx)):
                full[j] += int(val) * gy[j]**eta * ry[j]**eps
    subtotal = sum(v*pow(int(d*e), -1, modulus) for v, d, e in
                   zip(full, den_g_values, den_r_values))
    return (partial+subtotal) % modulus, width, giants


def main():
    # Fixed positive and comparison controls, not user-supplied targets.
    curves = [(43,31,(2,12)), (67,79,(2,22)), (79,67,(1,18)),
              (163,139,(2,34)), (211,199,(3,33)), (823,829,None),
              (8467,8563,None)]
    results = []
    for p,n,base in curves:
        assert p%12 == 7 and pow(7,(p-1)//2,p) == p-1
        if base is None:
            base = next((x,pow(y2,(p+1)//4,p)) for x in range(p)
                        if pow(y2 := (x**3+7)%p,(p-1)//2,p) == 1)
        squares = {y*y % p for y in range(1, p)}
        order = 1
        for x in range(p):
            rhs = (x**3+7) % p
            order += int(rhs == 0) + 2 * int(rhs in squares)
        assert order == n
        M = p**3
        G = (*canonical_padic_deuring_lift(*base,p,n,3),1)
        gx = [P[0] for P in multiples(G,(n-1)//2,M)]
        traces = {}
        sample = (1,2,3,5,7,n-2)
        tested = range(1,n) if n < 200 else sample
        for k in tested:
            R = proj_mul_mod_M(k,G,M)
            expected = sum(P[0]*pow(x,-1,M) for P,x in
                           zip(multiples(R,len(gx),M),gx)) % M
            got, width, giants = blocked_trace(G,R,n,p)
            assert got == expected, (p,n,k,got,expected)
            if k in sample:
                traces[k] = got
        assert traces[1] == len(gx) and traces[2] == traces[n-2]
        results.append(dict(p=p,n=n,base=base,width=width,giants=giants,
                            sample_traces_mod_p3=traces,direct_checks=len(tested)))
    print(json.dumps(results,indent=2))


if __name__ == "__main__":
    main()
