"""Paper 07. Recover the principal Heegner point and bound the index at 359.

The class-field action, the modular parametrization, the character height
formula and the local energy inequality are manuscript inputs. Arb balls
bound the index in the trace-zero reflection lattice and certify a polynomial
identity by the product formula at all nineteen conjugates. PARI/GP checks
the field, halving and all possible prime divisors of the residual index.
"""

import ast
from math import gcd, isqrt
from pathlib import Path
import re
import subprocess

import numpy as np
from flint import acb, arb, arb_mat, ctx, fmpz_mat, fmpz_poly
from sympy import primerange

from ecdlp_barriers.fricke_rank import reduced_forms, theta
from verify_paper7_heegner import (
    F, G, H, P, character, check, check_arithmetic, coefficients, period_data,
)

BOUND = 30000
TRUNC = 20000
DIM = (H-1)//2

# Primitive polynomial g of x(Q_1), in ascending order.
ABSCISSA = [
    -1868162590335016649147, 12700710492401121672489, -40798924683216747716401,
    82282454330439122384206, -116778481610712822308757, 123914835826767132881893,
    -101958366423164418159458, 66584791226209481211333, -35036707803781175364743,
    14994156489110527711166, -5244367609516992315640, 1500629106192803842884,
    -350291623336173947185, 66227199493413411089, -10012080308184540257,
    1185157081471063539, -106147031851121431, 6782747821266386,
    -276182347208086, 5393407061641,
]


def newform():
    """Use the trace verifier through P and vectorize the larger prime counts."""
    check(4*BOUND**3+BOUND**2+90*BOUND+157 < 2**63, "Point count overflow risk")
    initial = coefficients(P)
    a = [1]*(BOUND+1)
    for prime in primerange(2, BOUND+1):
        q = int(prime)
        if q <= P:
            trace = initial[q]
        else:
            x = np.arange(q, dtype=np.int64)
            chi = -np.ones(q, dtype=np.int8)
            chi[x*x % q] = 1
            chi[0] = 0
            trace = -int(chi[(((4*x+1)*x-90)*x+157) % q].sum(dtype=np.int64))
        old, cur, power = 1, trace, q
        while power <= BOUND:
            for m in range(1, BOUND//power+1):
                if m % q:
                    a[m*power] *= cur
            power *= q
            old, cur = cur, trace*cur - (q if q != P else 0)*old
    check(a[:P+1] == initial, "Hecke recurrences")
    return a


def represents(form, n):
    """Test primitive representation via 4aQ = (2ax+by)^2 + 359 y^2."""
    a, b, _ = form
    for y in range(isqrt(4*a*n//P)+1):
        m = 4*a*n-P*y*y
        s = isqrt(m)
        if s*s == m:
            for z in (s, -s):
                x, rem = divmod(z-b*y, 2*a)
                if rem == 0 and gcd(x, y) == 1:
                    return True
    return False


def class_order():
    """Identify the first ten powers of a prime over two up to inversion."""
    forms = list(reduced_forms(P))
    ordered = []
    for j in range(DIM+1):
        form, = [f for f in forms if f[1] > 0 and represents(f, 2**j)]
        ordered.append(form)
    check([(a, b) for a, b, _ in ordered] ==
          [(1, 1), (2, 1), (4, 3), (8, 5), (6, 5), (3, 1), (6, 1), (10, 9),
           (5, 1), (9, 1)], "Class representatives")
    orbit = ordered + [(a, -b, c) for a, b, c in ordered[:0:-1]]
    check(len(forms) == H and sorted(orbit) == sorted(forms), "Class order")
    return orbit


def pairings(a, forms, area):
    """First row of the Gram matrix over the full class field."""
    c = 4*arb.pi()/arb(P**3).sqrt().sqrt()
    t = c*arb(BOUND).sqrt()
    scale = arb(P).sqrt()/area
    tail = 64*c**(-3)*(-t).exp()*(t*t+2*t+2)*(arb.pi()/(2*t)).sqrt()*scale
    check(t > 26 and tail < arb(1)/10000, "Scaled Bessel tail")
    # Combine the square divisors once for all forms. Half the theta
    # coefficient counts ideals, changing the Bessel factor from 4 to 2.
    kernel = [0]+[2*(c*arb(n).sqrt()).bessel_k(0)/n for n in range(1, BOUND+1)]
    weights = [arb(0)]*(BOUND+1)
    for k in range(1, isqrt(BOUND)+1):
        factor = k*character(k, P)
        for i in range(1, BOUND//(k*k)+1):
            weights[i] += factor*kernel[i*k*k]
    weights = [w*z for w, z in zip(weights, a)]
    row = []
    for form in forms[:DIM+1]:
        value = sum(w*n for n, w in zip(theta(form, BOUND), weights) if n)
        row.append(scale*value+arb(0, tail.upper()))
    principal = row[0]
    height = principal/(2*H)
    check(74460 < 1000*principal < 74462 and 100*height < 196, "Principal height")
    print(f"Principal height coefficient {principal}, scaled tail < {tail.upper().str(8)}.")
    print(f"Absolute limiting x-height {height}.")
    return row + row[:0:-1]


def determinant(row):
    """Check the spectral determinant against the Gram matrix of the differences."""
    heights = [sum(x*(2*arb.pi()*j*k/H).cos() for k, x in enumerate(row))
               for j in range(DIM+1)]
    check(1034 < 100*heights[0] < 1035 and all(h > 0 for h in heights),
          "Trivial character and positivity")
    # Each vector has coefficients sigma^i + sigma^(-i) - 2 on the orbit of
    # A = Q/2. Absolute x-height divides the full-field pairing by 2H.
    indices = range(1, DIM+1)
    vectors = fmpz_mat([[int(k in (i, H-i))-2*int(k == 0) for k in range(H)]
                        for i in indices])
    volume_squared = (vectors*vectors.transpose()).det()
    check(volume_squared == H*2**DIM, "Euclidean Gram determinant")
    det = arb(volume_squared)
    for h in heights[1:]:
        det *= h/(8*H)

    def entry(i, j):
        return (2*row[i-j]+2*row[i+j]-4*row[i]-4*row[j]+4*row[0])/(8*H)

    direct = arb_mat([[entry(i, j) for j in indices] for i in indices]).det()
    check(det.overlaps(direct), "Spectral and direct determinants disagree")
    check(630 < 1000*det < 645, "Reflection determinant")
    print(f"Gram determinant {det} in dimension {DIM}.")


def geometric_bounds(y):
    """Enclose the heat integral majorant, height floor and Blichfeldt bound."""
    check(2 < y < arb(12)/5, "Rectangular period ratio")
    pi = arb.pi()
    gamma, delta = 5*pi/12, 2*pi
    # On the two axes use m^2 >= 1 + 3(m-1) and n^2 >= n respectively.
    axis = 2*(-gamma).exp()/(1-(-3*gamma).exp())
    heat = axis/gamma + (1+axis)*2/(delta*(delta.exp()-1))
    check(100*heat < 45, "Heat integral bound")
    n = 8*H
    lower = ((arb(1)/24-arb(1)/(6*n))*arb(P).log()-(arb(n).log()+arb(9)/10)/n)/2
    minimum = arb(998)/10000
    check(lower > minimum, "Energy bound")
    upper = (arb(645)/1000*(2/(pi*minimum))**DIM).sqrt()*(2+arb(DIM)/2).gamma()
    check(upper < 10**6, "Blichfeldt index bound")
    print(f"Heat integral <= {heat}, height >= {lower}, index <= {upper}.")


def height_loss():
    """Bound the loss for homogeneous duplication on both affine charts."""
    def reverse(poly):
        return fmpz_poly([poly[4-j] for j in range(5)])

    charts = [
        (F, G, [1441, -8, -48], [-4284, 450, -1, 12]),
        (reverse(F), reverse(G), [359, 278740, 926474, -3423228],
         [-69685, -218236, -3765190, 10182468]),
    ]
    for f, g, u, v in charts:
        check(fmpz_poly(u)*f+fmpz_poly(v)*g == P, "Duplication Bezout identity")
        check(sum(map(abs, u+v)) <= 19000000, "Archimedean loss")
    return arb(19000000).log()/3


def cm_integrals(a, forms):
    """Integrate at each CM lift, grouping exponents modulo twice the leading coefficient."""
    check(TRUNC < len(a), "Insufficient Fourier coefficients")
    step = (-2*arb.pi()/arb(P).sqrt()).exp()
    for u, v, _ in forms:
        d = (v*pow(P, -1, 2*u)) % (2*u)
        check((P*d-v) % (2*u) == 0 and (P*d*d+1) % (4*u) == 0, "CM lift")
        q = (acb(-1/arb(P).sqrt(), -d)*arb.pi()/u).exp()
        radius = abs(q)
        tail = 2*radius**(TRUNC+1)/(1-radius)
        check(tail < arb(10)**(-140), "CM series tail")
        err = arb(0, tail.upper())
        z = acb(err, err)
        for i in range(1, 2*u+1):
            t = arb(0)
            for n in reversed(range(i, TRUNC+1, 2*u)):
                t = step*t+arb(a[n])/n
            z += q**i*t
        yield z


def recover(a, forms, w, tau, height):
    """Test g(x) at every conjugate and compare with its global height bound."""
    check(len(ABSCISSA) == H+1 and ABSCISSA[-1] > 0 and gcd(*ABSCISSA) == 1,
          "Expected a primitive degree-19 polynomial")
    naive = height+height_loss()
    norm = sum(map(abs, ABSCISSA))
    bound = H*naive+arb(norm).log()
    check(100*naive < 755 and bound < 199, "Polynomial value height")
    points = []
    for z in cm_integrals(a, forms):
        x = (z/w).elliptic_p(tau)/w**2-arb(1)/12
        check(all(not x.overlaps(y) for y in points), "Unseparated conjugates")
        points.append(x)
        value = 0
        for coef in reversed(ABSCISSA):
            value = value*x+coef
        check(abs(value) < arb(-220).exp(), "Insufficient precision for the product formula")
    check(len(points) == H, "Orbit size")
    print(f"Naive height < 7.55, coefficient sum {norm}.")
    print(f"All {H} residuals < exp(-220), value height < 199.")


def verify_index():
    """Require the same polynomial in the text, interval proof and GP replay."""
    gp = Path(__file__).with_name("verify_paper7_index359.gp").resolve()
    vector = gp.read_text().split("abscissa359() = Polrev(", 1)[1].split(")", 1)[0]
    check(ast.literal_eval(vector) == ABSCISSA, "GP abscissa polynomial")
    paper = (gp.parents[2] / "preprints" / "explicit-class-field-theory"
             / "07-modular-curve-reciprocity-tower" / "heegner359_index.tex")
    printed = paper.read_text().split("coefficients in ascending order", 1)[1]
    printed = printed.split(r"\end{aligned}", 1)[0]
    check(list(map(int, re.findall(r"-?\d+", printed))) == ABSCISSA,
          "Manuscript abscissa polynomial")
    result = subprocess.run(["gp", "-fq", "-s", "128M", gp.name], cwd=gp.parent,
                            stdin=subprocess.DEVNULL, capture_output=True, text=True)
    print(result.stdout, end="")
    check(result.returncode == 0 and not result.stderr and
          result.stdout.strip() == "Index verified at 8735 primes by 78575 factor tests.",
          f"GP replay failed. {result.stderr}")


def main():
    check_arithmetic()
    forms = class_order()
    a = newform()
    with ctx.workprec(480):
        area, imag = period_data()
        w = area/imag
        tau = acb(0, imag/w)
        g2, g3 = tau.elliptic_invariants()
        check((12*g2/w**4).contains(1081) and (216*g3/w**6).contains(-35533),
              "Period convention")
        with ctx.workprec(128):
            row = pairings(a, forms, area)
            determinant(row)
            geometric_bounds(w/imag)
        recover(a, forms, w, tau, row[0]/(2*H))
    verify_index()


if __name__ == "__main__":
    main()
