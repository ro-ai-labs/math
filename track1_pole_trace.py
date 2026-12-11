#!/usr/bin/env python3
"""Certified mixed and pole-canceled trace measurements on fixed synthetic E7 curves.

Each f-ratio is a global unit: pass locally to a potentially good model
(j=0) and discard the vertical multiplicity of f, common to numerator and
denominator. The horizontal divisor of each f used below is supported on
E[2] and E[3]. A point of order n>3 and its nonzero multiples reduce either
away from those supports or to O in residual characteristic n. In the latter
case the valuations at O agree by [k]t = k*t + O(t^2). The ratio thus has
valuation zero everywhere. The sum on ker(pi-1)/{+1,-1} is Galois invariant
over Q(omega). Each ratio is CM-invariant as a function of its denominator
point. Grouping by the free order-three action similarly makes the trace/3
an algebraic integer in Q(omega). For the linear combination we use the
same assertion on the two original x-traces.

Arb complex balls certify the unique Eisenstein integer in each enclosure,
independently checked by summation on the finite curve. Multiplicative-order
correlation computes a whole *labeled table*, given the labels. Its run time
is not an algorithm for evaluating a single trace on unlabeled input.
"""

import json
import math
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / '.pylibs'))
import flint
import sympy as sp
from blueprint_obj1_cm_comparison_microscope import (
    canonical_padic_deuring_lift,
    complete_add_mod_M,
    find_frobenius_eisenstein,
)
from holy_grail_pgl3_lll_cubic_xedni import ec_add7

FIELD_PRIMES = (43, 67, 79, 163, 211, 823, 1051, 2143, 4159, 8467)


def toy_orbit(p):
    roots = {y*y % p: y for y in range(1, p)}
    rhs = [(x**3 + 7) % p for x in range(p)]
    n = 1 + sum(1 if z == 0 else 2 * (z in roots) for z in rhs)
    assert p % 12 == 7 and 7 not in roots and sp.isprime(p) and sp.isprime(n) and n != p
    x = next(x for x, z in enumerate(rhs) if z in roots)
    generator = (x, roots[rhs[x]])
    points = [None, generator]
    for _ in range(2, n):
        points.append(ec_add7(points[-1], generator, p))
    assert ec_add7(points[-1], generator, p) is None
    return n, points


def complex_tables(n, omega, pi_minus_one):
    """Use raw lattice coordinates. Scale factors cancel in all tested ratios."""
    h = (n-1)//2
    x = [None] + [(flint.acb(m)/pi_minus_one).elliptic_p(omega) for m in range(1,h+1)]
    x.extend(reversed(x[1:]))
    b = -omega.elliptic_invariants()[1]/4
    # y_m/y_1 from x(mP-P) - x(mP+P), avoiding a square-root sign choice.
    y1_sq = x[1]**3 + b
    y = [None, flint.acb(1)]
    for m in range(2,h+1):
        y.append((x[m-1]-x[m+1])*(x[m]-x[1])**2/(4*y1_sq))
    y.extend([-v for v in reversed(y[1:])])
    assert all((y[m]**2*y1_sq - x[m]**3 - b).contains(0) for m in range(1,h+1))
    canceled = [None] + [x[m]-4*x[2*m % n] for m in range(1,n)]
    assert all((canceled[m] - 9*b*x[m]/(x[m]**3+b)).contains(0) for m in range(1,h+1))
    return {'x':x, 'x_squared':[None]+[v*v for v in x[1:]],
            'y_over_x':[None]+[y[m]/x[m] for m in range(1,n)], 'x_minus_4x2':canceled}


def field_tables(p, n, pts):
    x = [None]+[pt[0] for pt in pts[1:]]
    return {'x':x, 'x_squared':[None]+[v*v % p for v in x[1:]],
            'y_over_x':[None]+[y*pow(xm,-1,p) % p for xm,y in pts[1:]],
            'x_minus_4x2':[None]+[(x[m]-4*x[2*m % n]) % p for m in range(1,n)]}


def mixed_mod_p_squared(p, n, points):
    modulus = p*p
    x, y = canonical_padic_deuring_lift(*points[1], p, n, prec=2)
    generator = (x, y, 1)
    current = (0, 1, 0)
    values = [None]
    for xm, ym in points[1:]:
        current = complete_add_mod_M(current, generator, modulus)
        x, y, z = current
        assert z%p and (x-z*xm)%p == (y-z*ym)%p == 0
        values.append(y*pow(x,-1,modulus)%modulus)
    return values


def trace_table(values, scalars, p=None, denominator=None):
    """Cyclic convolution on F_n^*, summing the even summand over ± orbits."""
    denominator = values if denominator is None else denominator
    length = len(scalars)
    forward = [values[k] for k in scalars]
    reverse = [denominator[scalars[-j]] for j in range(length)]
    if p:
        reciprocal = [pow(v, -1, p) for v in reverse]
        product = flint.fmpz_poly(forward)*flint.fmpz_poly(reciprocal)
        return {k:int(product[j]+product[j+length])*pow(2,-1,p) % p for j,k in enumerate(scalars)}
    product = flint.acb_poly(forward)*flint.acb_poly([1/v for v in reverse])
    return {k:(product[j]+product[j+length])/2 for j,k in enumerate(scalars)}


def norm(u,v):
    return u*u-u*v+v*v


def divide_by_alpha(u, v, a, b):
    """Divide u+v*omega by a+b*omega using its conjugate."""
    denominator = norm(a,b)
    re, re_rem = divmod(u*(a-b)+v*b, denominator)
    im, im_rem = divmod(a*v-b*u, denominator)
    assert re_rem == im_rem == 0
    return re, im


def exact_mixed_doubling(alpha):
    """Choose u = alpha/epsilon congruent to 1 modulo 2(1-omega)."""
    a,b = alpha
    for c,d in ((1,0),(-1,0),(0,1),(0,-1),(-1,-1),(1,1)):
        if (a-c)%2 or (b-d)%2 or (a+b-c-d)%3:
            continue
        # Conjugating the unit gives its inverse.
        e,f = a*(c-d)+b*d-1, b*c-a*d
        assert e%2 == f%2 == 0
        return (f*f-e*e)//4, (f*f-2*e*f)//4
    raise AssertionError('missing unit associate')


def voronoi(u,v,a,b,scale):
    """Strictly inside cell of scale*pi, boundary, or outside. Norm is squared."""
    a,b = scale*a,scale*b
    gap = norm(a,b) - max(abs((2*u-v)*c+(2*v-u)*d) for c,d in ((a,b),(-b,a-b),(b-a,-a)))
    return (gap>0) - (gap<0)


def summarize(entries, a, b, scalars, cm):
    norms = [norm(*entries[k]) for k in scalars]
    others = [norm(*entries[k]) for k in scalars if k not in cm]
    def cell_counts(c, d, scale):
        decisions = [voronoi(*entries[k],c,d,scale) for k in scalars]
        return {name:decisions.count(i) for name,i in [('unique',1),('tie',0),('outside',-1)]}
    return {'count':len(scalars), 'rms':math.sqrt(statistics.mean(norms)),
            'median':math.sqrt(statistics.median(norms)), 'max':math.sqrt(max(norms)),
            'non_cm_rms':math.sqrt(statistics.mean(others)), 'non_cm_max':math.sqrt(max(others)),
            'nearest_mod_p':cell_counts(a,b,1), 'nearest_mod_p_in_3O':cell_counts(a,b,3),
            'nearest_mod_p_squared_in_3O':cell_counts(a*a-b*b,2*a*b-b*b,3)}


def measure(p, omega):
    n, points = toy_orbit(p)
    a,b = find_frobenius_eisenstein(p,n)[0]
    beta = -a*pow(b,-1,p) % p
    lam = (1-a)*pow(b,-1,n) % n
    g = int(sp.primitive_root(n))
    scalars = [pow(g,j,n) for j in range(n-1)]
    cm = {s*pow(lam,j,n)%n for s in (1,-1) for j in range(3)}
    cf = complex_tables(n, omega, a-1+b*omega)
    ff = field_tables(p,n,points)
    mixed_p2 = trace_table(mixed_mod_p_squared(p,n,points),scalars,p*p)
    beta2 = (beta-(beta*beta+beta+1)*pow(2*beta+1,-1,p*p))%(p*p)
    assert (beta2*beta2+beta2+1)%(p*p) == 0
    result = {}
    for label, weight, parity in [('x',-2,1),('x_squared',-4,1),('y_over_x',-1,-1),
                                   ('x_minus_4x2',4,1),('canceled_over_x',None,1)]:
        name = 'x_minus_4x2' if weight is None else label
        ctrace = trace_table(cf[name],scalars,denominator=cf['x'] if weight is None else None)
        ftrace = trace_table(ff[name],scalars,p,ff['x'] if weight is None else None)
        entries = {}
        for k in scalars:
            vball = ctrace[k].imag/omega.imag
            uball = ctrace[k].real+vball/2
            u,v = int(uball.unique_fmpz()), int(vball.unique_fmpz())
            assert u%3 == v%3 == 0
            assert (u+v*beta)%p == ftrace[k]
            if label == 'y_over_x':
                assert (u+v*beta2)%(p*p) == mixed_p2[k]
            expect = 0 if weight is None else -pow(k,weight,n)*pow(2,-1,n)
            assert (u+v*lam-expect)%n == 0
            entries[k] = (u,v)
        assert all(entries[n-k] == tuple(parity*t for t in entries[k]) for k in scalars)
        if weight is not None:
            assert all(norm(*entries[k]) == ((n-1)//2)**2 for k in cm)
        result[label] = summarize(entries,a,b,scalars,cm)
        if label == 'canceled_over_x':
            normalized = {k:divide_by_alpha(*value,a-1,b) for k,value in entries.items()}
            assert all(u%3 == v%3 == 0 for u,v in normalized.values())
            for k, (u,v) in normalized.items():
                assert (u+v*beta)*(a-1+b*beta)%p == ftrace[k]
            row = summarize(normalized,a,b,scalars,cm)
            residues = {(u+v*lam)%n for u,v in normalized.values()}
            row['distinct_residues_mod_alpha'] = len(residues)
            row['distinct_eisenstein_values'] = len(set(normalized.values()))
            row['unsigned_classes'] = (n-1)//2
            result['canceled_over_x_div_alpha'] = row
        if label == 'y_over_x':
            assert entries[2] == exact_mixed_doubling((a-1,b))
            result[label]['doubling_coefficients'] = entries[2]
            result[label]['doubling_abs_over_n'] = math.sqrt(norm(*entries[2]))/n
    # Positive control for different weights: order-three orbit cancellation kills T^(2,1).
    mismatch = trace_table(cf['x_squared'],scalars,denominator=cf['x'])
    assert all(v.contains(0) and v.abs_upper()<flint.arb('1e-20') for v in mismatch.values())
    assert not any(trace_table(ff['x_squared'],scalars,p,ff['x']).values())
    print(p,n,[(k,round(v['rms'],2),v['nearest_mod_p_in_3O']['unique']) for k,v in result.items()],flush=True)
    return {'p':p,'n':n,'trace_count_per_function':n-1,'measurements':result}


def main():
    flint.ctx.prec = 180
    flint.ctx.threads = 1
    omega = flint.acb(-1,flint.arb(3).sqrt())/2
    rows = [measure(p,omega) for p in FIELD_PRIMES]
    out = {'precision_bits':flint.ctx.prec,'field_primes':FIELD_PRIMES,
           'controls':['unit-associate amplitudes','signed parity','complex/finite-field agreement',
                       'formal congruences','T^(2,1) vanishes','duplication pole cancellation identity',
                       'mixed doubling equals -(alpha/epsilon-1)^2/4',
                       'mixed trace agrees with an independent orbit lifted modulo p squared'],
           'rows':rows}
    (ROOT/'track1_pole_results.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__ == '__main__':
    main()
