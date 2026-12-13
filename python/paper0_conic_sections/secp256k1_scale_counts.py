"""Count mixed pairs of rotated triples on secp256k1 (paper, Section 4).

Full recomputation uses PARI/GP with the seadata package. --verify checks
recorded arithmetic and sign witnesses using only the Python standard library.
"""

import argparse
import json
from math import isqrt
from pathlib import Path
import subprocess

from secp256k1_support_counts import BASE_ORDER, FIELD_PRIME, exact_quotient
from secp_scale_witness import certify_orders, verify_certificate


# A is an element of the indicated finite field even when its value is zero.
GP_QUOTIENT = """
fiveisogenous(E,base) = {
  my(parts=factor(elldivpol(E,5)),g,u,doubled,target);
  if(matsize(parts)[1]!=2 || poldegree(parts[1,1])!=2 || poldegree(parts[2,1])!=10,
     error("unexpected factor degrees for the 5/4 shape"));
  g=parts[1,1]; u=Mod(variable(g),g);
  doubled=(3*u^2+E.a4)^2/(4*(u^3+E.a4*u+E.a6))-2*u;
  if(subst(g,variable(g),doubled)!=0,error("kernel roots not closed under doubling"));
  target=ellinit(ellisogeny(E,g,1),base);
  if(target.j!=0,error("expected a degree-five quotient with j=0"));
  target
};
quotienttrace(p,l) = {
  my(r,base,A,E);
  if(kronecker(l,p)==1, base=p; r=sqrt(Mod(l,p)),
     base=ffgen(x^2-Mod(l,p),'r); r=base);
  A=r^3+r^(-3);
  E=ellinit([-3*(2*A+5),A^2+14*A+22],base);
  if(p==2^256-2^32-977 && (4*Mod(l,p)^3==5 || 5*Mod(l,p)^3==4),
     E=fiveisogenous(E,base));
  ellap(E)
};
"""


def character(a, p):
    value = pow(a % p, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def elliptic_traces(gp, inputs):
    commands = [GP_QUOTIENT]
    for p, scale in inputs:
        commands.append(f'iferr(print(quotienttrace({p},{scale})),e,print(e);quit(1))')
    run = subprocess.run([gp, '-fq', '-s', '512M'], input='\n'.join(commands + ['quit\n']),
                         text=True, capture_output=True)
    if run.returncode or run.stderr:
        raise RuntimeError(run.stdout + run.stderr)
    traces = [int(line) for line in run.stdout.splitlines()]
    if len(traces) != len(inputs):
        raise ArithmeticError('PARI did not return one trace per scale')
    return traces


def valid_scale(p, scale):
    if pow(scale, 3, p) in (0, 1):
        raise ValueError(f'scale {scale} must be nonzero with cube different from one')


def candidates(p, elliptic_trace):
    square = 3 * (2*p - elliptic_trace)
    magnitude = isqrt(square)
    if magnitude*magnitude != square or abs(elliptic_trace) > 2*p:
        raise ArithmeticError('invalid quadratic-field elliptic trace')
    center = p*p + 1 + 3*p - elliptic_trace
    return magnitude, (center - (p+1)*magnitude, center + (p+1)*magnitude)


def sample(p, scale, elliptic_trace, witness=None):
    valid_scale(p, scale)
    epsilon = character(scale, p)
    record = {'scale': scale, 'cube_mod_p': pow(scale, 3, p),
              'elliptic_field_degree': 1 if epsilon == 1 else 2,
              'elliptic_trace': elliptic_trace}
    if epsilon == 1:
        if abs(elliptic_trace) > isqrt(4*p) or witness is not None:
            raise ValueError('invalid prime-field trace record')
        trace = -elliptic_trace
    else:
        magnitude, orders = candidates(p, elliptic_trace)
        if not magnitude:
            raise ArithmeticError('zero trace contradicts orbit parity at the SEC 2 prime')
        c = pow(scale, 3, p)
        if witness is None:
            witness = certify_orders(p, c, orders)
        if not verify_certificate(p, c, orders, witness):
            raise ArithmeticError(f'scale {scale}: sign witness {witness.get("status")} or failed replay')
        record['sign_witness'] = witness
        trace = magnitude if witness['order'] == orders[0] else -magnitude
    mixed = exact_quotient(p + epsilon + trace, 6)
    marked = (p - 1) // 3
    if mixed % 2 or not 0 <= mixed <= marked:
        raise ArithmeticError('invalid mixed orbit count')
    multiplicity = 2 if pow(scale, 3, p) == p-1 else 1
    record.update(genus_two_trace=trace, genus_two_points=p+1-trace,
                  marked_pairs=marked, marked_mixed=mixed,
                  distinct_supports=exact_quotient(marked, multiplicity),
                  distinct_mixed_supports=exact_quotient(mixed, multiplicity))
    return record


def mean_counts():
    p = FIELD_PRIME
    orbits = (p-1)//3
    rational = exact_quotient(BASE_ORDER-1, 6)
    twisted = orbits-rational
    return {'rational_orbits': rational, 'twisted_orbits': twisted,
            'ordered_distinct_pairs': orbits*(orbits-1),
            'mixed_ordered_pairs': 2*rational*twisted}


def small_checks(gp):
    # For these primes, 7 is a noncube, so all abscissae are nonbranch.
    inputs = [(p, scale) for p in (13, 31, 37, 43)
              for scale in range(1, p) if pow(scale, 3, p) != 1]
    groups = {p: {} for p, _ in inputs}
    for (p, scale), elliptic in zip(inputs, elliptic_traces(gp, inputs)):
        assert pow(7, (p-1)//3, p) != 1
        c, eps = pow(scale, 3, p), character(scale, p)
        # Enumerate both the projective curve and the starting rotation orbits.
        values = [character((7+x**3)*(7+c*x**3), p) for x in range(p)]
        t = -eps - sum(values)
        if eps == 1:
            assert t == -elliptic
        else:
            magnitude, orders = candidates(p, elliptic)
            assert abs(t) == magnitude
            # Count C(F_p^2) separately via the norm on F_p[s], s^2=scale.
            chars = [character(x, p) for x in range(p)]
            n2 = p*p+2
            for u in range(p):
                for v in range(p):
                    real = (u**3+3*u*v*v*scale) % p
                    imag = (3*u*u*v+v**3*scale) % p
                    product_norm = ((7+real)**2-scale*imag**2)*((7+c*real)**2-scale*(c*imag)**2)
                    n2 += chars[product_norm % p]
            assert p*p+1-n2 == -elliptic
            n1 = p+1-t
            assert (n1*n1+n2)//2-p == orders[0 if t >= 0 else 1]
        cubes = {pow(x, 3, p) for x in range(1, p)}
        mixed = sum(character(7+a, p) != character(7+c*a, p) for a in cubes)
        assert mixed*6 == p+eps+t and mixed % 2 == 0
        groups[p][c] = mixed
    for p, counts in groups.items():
        cubes = {pow(x, 3, p) for x in range(1, p)}
        positive = sum(character(7+a, p) == 1 for a in cubes)
        assert sum(counts.values()) == 2*positive*(len(cubes)-positive)
    return len(inputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gp', default='gp', help='PARI/GP executable')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--scale', type=int, action='append', help='integer scale, may be repeated')
    mode.add_argument('--small-check', action='store_true', help='exhaustively test four small fields')
    mode.add_argument('--verify', type=Path, help='replay a saved report conditional on its elliptic traces')
    args = parser.parse_args()
    p = FIELD_PRIME
    if args.small_check:
        print(f'Checked {small_checks(args.gp)} scales by direct enumeration.')
    elif args.verify:
        report = json.loads(args.verify.read_text())
        rows = report['samples']
        if report['prime'] != p or report['all_shapes'] != mean_counts() or not rows:
            raise ValueError('expected nonempty SEC 2 field report')
        for row in rows:
            if sample(p, row['scale'], row['elliptic_trace'], row.get('sign_witness')) != row:
                raise ValueError(f'inconsistent record for scale {row["scale"]}')
        print(f'Replayed arithmetic and sign witnesses for {len(rows)} scales.')
    else:
        # Cubing is invertible on the cube subgroup of this prime field.
        cube_order = (p-1)//3
        five_fourths = 5 * pow(4, -1, p) % p
        special = pow(five_fourths, pow(3, -1, cube_order), p)
        if pow(special, 3, p) != five_fourths:
            raise ArithmeticError('the additional shape requires a cube root of 5/4')
        scales = args.scale or [-1, 2, 3, 16, special]
        for scale in scales:
            valid_scale(p, scale)
        traces = elliptic_traces(args.gp, [(p, scale) for scale in scales])
        rows = [sample(p, scale, trace) for scale, trace in zip(scales, traces)]
        print(json.dumps({'prime': p, 'all_shapes': mean_counts(), 'samples': rows}, indent=2))


if __name__ == '__main__':
    main()
