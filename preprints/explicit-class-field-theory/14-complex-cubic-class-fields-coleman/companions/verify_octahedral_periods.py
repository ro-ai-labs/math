"""Finite checks for octahedral_periods.tex, Paper 14.

Run python3 -B verify_octahedral_periods.py with python-flint 0.9.0.
The analytic inputs are the saved rigorous gamma enclosures. This does
not integrate a modular period or test exact membership in a log lattice.
"""

import json
from math import factorial, gcd
from pathlib import Path
import sys

from flint import arb, arb_mat, ctx, fmpz, fmpz_poly, nmod_poly

PAPER = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PAPER / "companions"), str(PAPER / "src")]
from verify_unit_determinants import eval_table, require
from verify_deg162_and_coleman41 import decompress_T27_b27
from verify_bcg_elliptic_gamma import BEZOUT_A, BEZOUT_B, cubic_roots_D31


def symbol(a, p):
    b = pow(a, (p-1)//2, p)
    return -1 if b == p-1 else b


def local_checks():
    x = fmpz_poly([0, 1])
    h = x**4 + 2*x**3 - 5*x**2 + 5*x - 2
    require(h.resultant(h.derivative()) == -31*11**2, "quartic discriminant")
    require(h == (x*x+x-3)**2+11*(x-1), "quartic at 11")
    require(11*31**2 == 10571, "level")
    for p, shape in ((11, [(2, 2)]), (31, [(1, 2), (2, 1)])):
        q = nmod_poly([int(a) for a in h], p)
        require(sorted((f.degree(), k) for f, k in q.factor()[1]) == shape,
                f"quartic factorization at {p}")
        t = nmod_poly([0, 1], p)
        if p == 11:
            require(t**3+t-1 == (t+2)*(t*t-2*t+5) and symbol(-16, p) == -1,
                    "odd Frobenius at 11")
        else:
            require(q == (t+22)**2*(t*t+20*t+26), "local equation at 31")
        require((p*p-1) % 9 != 0, "generator in the real tower")

    seen, count = set(), 0
    for p in range(3, 4097, 2):
        if p in (11, 31) or not fmpz(p).is_prime():
            continue
        cubic = nmod_poly([-1, 1, 0, 1], p)
        quartic = nmod_poly([-2, 5, -5, 2, 1], p)
        trace = sum(symbol(-2-int(t), p) for t, _ in cubic.roots())
        standard = len(quartic.roots())-1
        require(trace == symbol(p, 11)*standard, f"induced trace at {p}")
        rotation = standard * symbol(p, 31)
        require(rotation*symbol(p, 11)*symbol(p, 31) == trace, "adjoint twist")
        seen.add(rotation)
        count += 1
    require(seen == {-1, 0, 1, 3}, "all rotation traces")
    # Compute (alpha/beta)^j + (beta/alpha)^j by recurrence.
    for trace in seen:
        r = trace-1
        powers = [2, r]
        for j in range(2, 13):
            powers.append(r*powers[-1]-powers[-2])
        coeff = [k+1+sum((k+1-j)*powers[j] for j in range(1, k+1))
                 for k in range(13)]
        product = fmpz_poly(coeff)*(1-x)**2*(1-r*x+x*x)
        require(product % x**13 == 1-x*x, "Rankin local series")
    print(f"Quartic bad factors, {count} odd good primes and four local series pass.")


def convolve(x, y):
    m = len(x)
    return [sum(a*y[(j-i) % m] for i, a in enumerate(x)) for j in range(m)]


def project(x, d):
    return [sum(x[j::d]) for j in range(d)]


def cyclotomic(d):
    r = 3*d
    c = 341*r
    labels = {s*pow(2, j, r) % r: j for j in range(d) for s in (1, -1)}
    require(len(labels) == 2*d, "real cyclotomic labels")
    u = [arb(0) for _ in range(d)]
    for a in range(1, c//2+1):
        if gcd(a, c) == 1:
            sign = symbol(a, 11)*symbol(a, 31)
            u[labels[a % r]] += 2*sign*(2*(arb(a)/c).sin_pi()).log()
    coeff = [0]*d  # -B(S) applied to a delta mass at zero
    i, j = (2*labels[p % r] for p in (11, 31))
    for k, sign in ((0, -1), (i, -1), (j, 1), (i+j, 1)):
        coeff[k % d] += sign
    require(sum(coeff) == 0 and sum(map(abs, coeff)) <= 4, "augmentation")
    require(abs(fmpz_poly([1]*d).resultant(fmpz_poly(coeff))) == d,
            "nonconstant determinant")
    return u, coeff


def inputs():
    data = json.loads((PAPER / "results/bcg_R81_logs.json").read_text())
    require(data["parameters"] == [81, 180, 140, 78], "gamma parameters")
    _, theta, root = cubic_roots_D31(260)
    trace, coeff, _ = decompress_T27_b27()
    columns = [[arb(a) for a, _ in data[key]] for key in ("logs13", "logs17")]
    require(all(len(row) == 27 for row in (*columns, BEZOUT_A, BEZOUT_B)), "length")
    half, candidate = [], []
    for j in range(27):
        w = 2*(2*arb.pi()*pow(2, j, 81)/81).cos()
        v = (eval_table(trace, theta, w)+eval_table(coeff, theta, w)*root)/2
        candidate.append(2*abs(v).log())
        half.append(sum(e*col[(j+8*i) % 27] for col, row in
                        zip(columns, (BEZOUT_A, BEZOUT_B)) for i, e in enumerate(row)))
    squared = arb(0)
    for j, a in enumerate(columns[0]):
        diff = 2*a + 13*candidate[j]+candidate[(j+8) % 27]
        require(abs(diff)*10**155 < 3, "single smoothing error")
        squared += diff**2
    require(squared*10**310 < 81, "Euclidean error bound")
    require(0 < sum(candidate) < arb("1.12"), "base norm")
    return half, candidate


def determinant(x):
    d = len(x)
    return abs(arb_mat([[x[(j-i) % d] for i in range(d)] for j in range(d)]).det())


def real_base():
    require(factorial(9)*3**11 < 166*9**9, "Minkowski bound")
    norms = []
    for p in range(2, 166):
        if p == 3 or not fmpz(p).is_prime():
            continue
        f = next(i for i in range(1, 10) if pow(p, i, 27) in (1, 26))
        if p**f < 166:
            norms.append(p**f)
    require(norms == [53, 107, 109, 163], "small norms in F(9)")
    x = fmpz_poly([0, 1])
    y = x**3-3*x
    poly = y**3-3*y+1
    require(poly(2) == 3, "prime above three")
    rows = [
        [0, -7, 3, 11, -4, -6, 1, 1, 0],
        [-1, 6, 16, -14, -20, 7, 8, -1, -1],
        [-3, -4, 1, 13, 0, -7, 0, 1, 0],
        [5, -2, -29, 9, 27, -6, -9, 1, 1],
    ]
    require([abs(poly.resultant(fmpz_poly(r))) for r in rows] == norms, "principal primes")


def bounds(d, u, candidate, base):
    # Printed bounds on D_d and on c_(d/3) from the regulator companion.
    lo, hi, index, prev, a, cap, volume, exponent = {
        3: (arb("138.36"), arb("138.37"), 2, arb(".56"), "5.46", 9, 53, 310),
        9: (12556*10**9, 12557*10**9, 2, arb("138.37")/2,
            "5.28", 2750, 736*10**7, 938),
        27: (73319*10**54, 73321*10**54, 176*10**25, arb(12557)*10**9/2,
             "5.22", 157*10**11, 226, 2794),
    }[d]
    require(lo < determinant(candidate) < hi, "candidate determinant")
    h = 2*d//3
    a = arb(a)
    upper = 8*(a/2).cosh()**2*a.cosh()
    require(upper**(2*d) < 341**(3*d)*3**(3*(d+1)), "real unit norm")
    ball = (arb.pi()*d*a*a)**(h//2)/factorial(1+h//2)
    jacobian = arb(3).sqrt()**(d//3)
    bound = jacobian*determinant(u)/(base*2**h*ball)
    require(bound < cap, "real class quotient")
    # At d = 3,9 the separate saturation script proves triviality.
    relative = cap if d == 27 else 1
    kernel = jacobian*lo/index/prev/(2**h*relative)
    require(kernel > volume, "primitive covolume")
    radius = arb("7.5e-156")*(arb(27)/d).sqrt()
    require(volume > 3*10**exponent * radius**h, "subgroup size")
    require(exponent >= 155*h, "scalar cutoff")
    print(f"d = {d}, real class quotient bound {bound.str(8)}, "
          f"finite nonzero projected order > 10^{exponent}.")


def periods():
    half, candidate = inputs()
    last = None
    for d in (3, 9, 27):
        u, coeff = cyclotomic(d)
        alg = project(candidate, d)
        base = determinant(last[0]) if last else abs(sum(u))
        bounds(d, u, alg, base)
        kernel = convolve(u, coeff)
        period = convolve(kernel, project(half, d))
        proposal = convolve(kernel, alg)
        require(all(abs(a-b)*10**145 < 1 for a, b in zip(period, proposal)),
                "period comparison")
        require(abs(sum(period))*10**145 < 1, "sum zero")
        minor = arb_mat([[period[(j-i) % d] for i in range(d-1)]
                         for j in range(d-1)])
        require(abs(minor.det()) > 0, "period rank")
        if last:
            for high, low in zip((u, coeff, period), last):
                require(all(abs(a-b)*10**145 < 1 for a, b in zip(project(high, d//3), low)),
                        "fibre compatibility")
        last = u, coeff, period


if __name__ == "__main__":
    ctx.prec = 640
    local_checks()
    real_base()
    periods()
    print("PASS. Finite checks do not prove any metric identity.")
